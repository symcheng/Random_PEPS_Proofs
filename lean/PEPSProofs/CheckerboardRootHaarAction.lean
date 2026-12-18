import PEPSProofs.CheckerboardRootHaarSigned

/-! Realize the root Haar probe by a law-preserving rotation of the same
Gaussian root tensor. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (rotateEndpointSample rotateEndpointSample_coordinate)

section PhysicalRows

variable {I : Type*} [Fintype I] [DecidableEq I] {n p k : ℕ}

private def physicalBlockIndex (e : Fin n ≃ Fin p × Fin k) :
    Fin n × I ≃ Fin p × (Fin k × I) :=
  (e.prodCongr (Equiv.refl I)).trans (Equiv.prodAssoc _ _ _)

/-- A row unitary supported on the given physical slice, in the original
full row numbering. -/
def checkerboardFullRootRowUnitary (e : Fin n ≃ Fin p × Fin k) (s : Fin p)
    (W : unitaryGroup (Fin k) ℂ) : unitaryGroup (Fin n) ℂ :=
  ⟨(checkerboardSharpSliceUnitary s W).val.submatrix e e,
    Matrix.submatrix_equiv_mem_unitary.mpr (checkerboardSharpSliceUnitary s W).prop⟩

private theorem sharpSliceUnitary_physical_entry (s t u : Fin p)
    (W : unitaryGroup (Fin k) ℂ) (i j : Fin k) :
    (checkerboardSharpSliceUnitary s W).val (t, i) (u, j) =
      if u = t then (if t = s then W.val else 1) i j else 0 := by
  by_cases h : u = t
  · subst u
    simp [checkerboardSharpSliceUnitary, Matrix.blockDiagonal_apply]
  · simp [checkerboardSharpSliceUnitary, Matrix.blockDiagonal_apply, h, Ne.symm h]

private theorem deletionRows_rotate_endpoint (W : unitaryGroup (Fin k) ℂ)
    (g : Sample (Fin k × I)) :
    deletionGaussianRows (rotateEndpointSample W g) = W.val * deletionGaussianRows g := by
  ext r i
  exact rotateEndpointSample_coordinate W g r i

private theorem physicalBlock_rows_after_rotation
    (e : Fin n ≃ Fin p × Fin k) (s t : Fin p) (W : unitaryGroup (Fin k) ℂ)
    (g : Sample (Fin n × I)) :
    let R := rotateEndpointSample (I := I) (checkerboardFullRootRowUnitary e s W)
    let block (a : Sample (Fin n × I)) := closedRowBlock t (reindexSample (physicalBlockIndex e) a)
    deletionGaussianRows (block (R g)) =
      (if t = s then W.val else 1) * deletionGaussianRows (block g) := by
  intro R block
  ext i j
  dsimp only [R, block, deletionGaussianRows]
  rw [coordinate_closedRowBlock, coordinate_reindexSample, rotateEndpointSample_coordinate, Matrix.mul_apply]
  have hCoord (u : Fin p) (r : Fin k) : (physicalBlockIndex (I := I) e).symm (u, r, j) =
      (e.symm (u, r), j) := rfl
  simp only [hCoord, checkerboardFullRootRowUnitary, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · simp only [Equiv.apply_symm_apply, sharpSliceUnitary_physical_entry, ite_true,
      deletionGaussianRows, coordinate_closedRowBlock, coordinate_reindexSample, hCoord]
  · intro u _ hu
    simp only [Equiv.apply_symm_apply, sharpSliceUnitary_physical_entry, ite_eq_right hu, zero_mul]

omit [DecidableEq I] in
private theorem deletionRowOutput_of_left_rotated_rows {g h : Sample (Fin k × I)}
    (W : Matrix (Fin k) (Fin k) ℂ) (A : Matrix I I ℂ)
    (hRows : deletionGaussianRows h = W * deletionGaussianRows g) :
    deletionRowOutput A h = W * deletionRowOutput A g * Wᴴ := by
  simp only [deletionRowOutput, hRows, Matrix.conjTranspose_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

end PhysicalRows

section RootGraph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev RootInput (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev RootRows (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1
private abbrev FullRootRows (c : Cut G) (x : V) (D p : ℕ) := (p * D ^ (c.profile x).2) * D ^ (c.profile x).1

private theorem exists_rootPhysicalOrder (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ∃ e : Fin (FullRootRows c x D p) ≃ Fin p × Fin (RootRows c x D),
      ∀ (z : gaussianGraphSiteSample G D p x) (s : Fin p),
        checkerboardSliceSample c x hx s z =
          closedRowBlock s (reindexSample (physicalBlockIndex e) (checkerboardFullSample c x hx z)) := by
  refine ⟨?_, ?_⟩
  swap
  intro z s
  unfold checkerboardSliceSample physicalBlockIndex
  rfl

private def rootPhysicalOrder (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    Fin (FullRootRows c x D p) ≃ Fin p × Fin (RootRows c x D) :=
  (exists_rootPhysicalOrder c x hx).choose

private theorem rootPhysicalOrder_spec (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSiteSample G D p x) (s : Fin p) :
    checkerboardSliceSample c x hx s z =
      closedRowBlock s (reindexSample (physicalBlockIndex (rootPhysicalOrder c x hx))
        (checkerboardFullSample c x hx z)) :=
  (exists_rootPhysicalOrder c x hx).choose_spec z s

private theorem exists_rootNumberingIsometry (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ∃ E : gaussianGraphSiteSample G D p x ≃ₗᵢ[ℝ] Sample (Fin (FullRootRows c x D p) × RootInput c x D),
      ∀ z, E z = checkerboardFullSample c x hx z := by
  refine ⟨?_, ?_⟩
  swap
  intro z
  unfold checkerboardFullSample
  rfl

private def rootNumberingIsometry (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    gaussianGraphSiteSample G D p x ≃ₗᵢ[ℝ] Sample (Fin (FullRootRows c x D p) × RootInput c x D) :=
  (exists_rootNumberingIsometry c x hx).choose

private theorem rootNumberingIsometry_apply (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSiteSample G D p x) :
    rootNumberingIsometry c x hx z = checkerboardFullSample c x hx z :=
  (exists_rootNumberingIsometry c x hx).choose_spec z

private def rootSliceUnitary (c : Cut G) (x : V) (hx : x ∉ c.removed) (s : Fin p)
    (W : unitaryGroup (Fin (RootRows c x D)) ℂ) : unitaryGroup (Fin (FullRootRows c x D p)) ℂ :=
  checkerboardFullRootRowUnitary (rootPhysicalOrder c x hx) s W

/-- Act by the given row unitary on exactly one physical slice of the
native Gaussian root tensor. -/
def checkerboardRootSliceAction (c : Cut G) (x : V) (hx : x ∉ c.removed) (s : Fin p)
    (W : unitaryGroup (Fin (RootRows c x D)) ℂ) :
    gaussianGraphSiteSample G D p x ≃ₗᵢ[ℝ] gaussianGraphSiteSample G D p x :=
  let E := rootNumberingIsometry (D := D) (p := p) c x hx
  E.trans ((rotateEndpointSample (rootSliceUnitary c x hx s W)).trans E.symm)

theorem checkerboardRootSliceAction_measurePreserving (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) :
    MeasurePreserving (checkerboardRootSliceAction c x hx s W)
      (gaussianGraphSiteLaw G D p x) (gaussianGraphSiteLaw G D p x) :=
  ⟨(checkerboardRootSliceAction c x hx s W).continuous.measurable, stdGaussian_map _⟩

private theorem rootSliceAction_fullSample (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSiteSample G D p x) :
    checkerboardFullSample c x hx (checkerboardRootSliceAction c x hx s W z) =
      rotateEndpointSample (rootSliceUnitary c x hx s W) (checkerboardFullSample c x hx z) := by
  simp only [← rootNumberingIsometry_apply, checkerboardRootSliceAction,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The exact row action on the retained branch, and the identity on
every unused physical block, of the same full native Gaussian sample. -/
theorem checkerboardRootSliceAction_slice_rows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s t : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSiteSample G D p x) :
    deletionGaussianRows (checkerboardSliceSample c x hx t (checkerboardRootSliceAction c x hx s W z)) =
      (if t = s then W.val else 1) * deletionGaussianRows (checkerboardSliceSample c x hx t z) := by
  rw [rootPhysicalOrder_spec c x hx (checkerboardRootSliceAction c x hx s W z) t,
    rootPhysicalOrder_spec c x hx z t, rootSliceAction_fullSample]
  exact physicalBlock_rows_after_rotation (rootPhysicalOrder c x hx) s t W (checkerboardFullSample c x hx z)

/-- The native Gaussian action yields conjugation by the adjoint for the
retained Haar probe, while the rest of the graph draw stays fixed. -/
def checkerboardGraphRootHaarAction (c : Cut G) (x : V) (hx : x ∉ c.removed) (s : Fin p)
    (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p) :
    gaussianGraphSamples G D p :=
  let E := gaussianGraphSplit G D p x
  E.symm ((E z).1, checkerboardRootSliceAction c x hx s (star W) (E z).2)

theorem checkerboardGraphRootHaarAction_measurePreserving (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) :
    MeasurePreserving (checkerboardGraphRootHaarAction c x hx s W)
      (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) := by
  have hSplit := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) x
  have hP := (MeasurePreserving.id (gaussianGraphOutsideLaw G D p x)).prod
    (checkerboardRootSliceAction_measurePreserving c x hx s (star W))
  exact hSplit.symm.comp (hP.comp hSplit)

theorem checkerboardGraphRootHaarAction_off_root (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (v : V) (hv : v ≠ x) :
    checkerboardGraphRootHaarAction c x hx s W z v = z v := by
  exact splitFreshVertex_symm_off_root x _ ⟨v, hv⟩

private theorem checkerboardGraphRootHaarAction_root (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p) :
    checkerboardGraphRootHaarAction c x hx s W z x = checkerboardRootSliceAction c x hx s (star W) (z x) :=
  splitFreshVertex_symm_root x _

private theorem unitary_row_trace {m : ℕ} (W : unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) : (W.val * A * W.valᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle,
    show W.valᴴ * W.val = 1 from Unitary.star_mul_self_of_mem W.property, Matrix.one_mul]

/-- The retained row output is conjugated by the adjoint of the tested
Haar unitary, simultaneously for every signed and positive input. -/
theorem checkerboardGraphRootHaarAction_slice_output (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (A : Matrix (RootInput c x D) (RootInput c x D) ℂ) :
    let g := checkerboardSliceSample c x hx s (z x)
    let g' := checkerboardSliceSample c x hx s (checkerboardGraphRootHaarAction c x hx s W z x)
    deletionRowOutput A g' = W.valᴴ * deletionRowOutput A g * W.val := by
  intro g g'
  have hRows : deletionGaussianRows g' = (star W).val * deletionGaussianRows g := by
    dsimp only [g', g]
    rw [checkerboardGraphRootHaarAction_root, checkerboardRootSliceAction_slice_rows, ite_eq_left rfl]
  rw [deletionRowOutput_of_left_rotated_rows _ A hRows,
    show (star W).val = W.valᴴ from rfl, Matrix.conjTranspose_conjTranspose]

/-- Both retained denominators and the signed scalar trace are invariant,
because this equality holds for every input to the retained channel. -/
theorem checkerboardGraphRootHaarAction_slice_trace (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (A : Matrix (RootInput c x D) (RootInput c x D) ℂ) :
    (deletionRowOutput A (checkerboardSliceSample c x hx s (checkerboardGraphRootHaarAction c x hx s W z x))).trace =
      (deletionRowOutput A (checkerboardSliceSample c x hx s (z x))).trace := by
  rw [checkerboardGraphRootHaarAction_slice_output, Matrix.trace_mul_cycle,
    show W.val * W.valᴴ = 1 from Unitary.coe_mul_star_self W, Matrix.one_mul]

/-- The full comparator denominator of the same sample is invariant
under the supported row rotation as well. -/
theorem checkerboardGraphRootHaarAction_full_trace (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (A : Matrix (RootInput c x D) (RootInput c x D) ℂ) :
    (deletionRowOutput A (checkerboardFullSample c x hx (checkerboardGraphRootHaarAction c x hx s W z x))).trace =
      (deletionRowOutput A (checkerboardFullSample c x hx (z x))).trace := by
  rw [checkerboardGraphRootHaarAction_root, rootSliceAction_fullSample]
  let J := rootSliceUnitary c x hx s (star W)
  have hRows := deletionRows_rotate_endpoint J (checkerboardFullSample c x hx (z x))
  rw [deletionRowOutput_of_left_rotated_rows _ A hRows]
  exact unitary_row_trace J _

/-- The root row action leaves the actual true prefix weight of the
deleted cut unchanged. -/
theorem checkerboardGraphRootHaarAction_exteriorWeight (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (hD : D ≠ 0) (H U : Finset V) (h : H → Fin p) :
    bornTiltWeight (gaussianGraphRows (checkerboardGraphRootHaarAction c x hx s W z))
      H (U \ (c.fullDeletion x).removed) h =
        bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h := by
  rw [checkerboardExteriorBornWeight_eq c x hD H U h, checkerboardExteriorBornWeight_eq c x hD H U h z]
  let E := gaussianGraphSplit G D p x
  have hE : (E (checkerboardGraphRootHaarAction c x hx s W z)).1 = (E z).1 := by
    change (E (E.symm ((E z).1, checkerboardRootSliceAction c x hx s (star W) (E z).2))).1 = (E z).1
    rw [E.apply_symm_apply]
  rw [hE]

open FrontierParseval (readRight)
open FrontierFive (indexedObservable)
open FrontierTracelessBasis (numberedObservable)

private abbrev RootJointInput (c : Cut G) (x : V) (D : ℕ) :=
  (c.FreshEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)

private theorem rootAction_cutAmplitude_eq_of_agree (c : Cut G) (x : V) (U : Finset V)
    (A B : SiteRows G D p) (hRows : ∀ v ≠ x, A v = B v) :
    (c.fullDeletion x).cutAmplitude A U = (c.fullDeletion x).cutAmplitude B U := by
  let d := c.fullDeletion x
  have hSite (v : d.Remaining) : v.val ≠ x :=
    fun h ↦ v.property (h.symm ▸ Finset.mem_insert_self x c.removed)
  exact d.cutAmplitude_congr (fun v ↦ hRows v.val (hSite v)) (fun _ ↦ Iff.rfl)

private theorem rootAction_cutState_eq_of_agree (c : Cut G) (x : V) (U : Finset V)
    (A B : SiteRows G D p) (hRows : ∀ v ≠ x, A v = B v) :
    (c.fullDeletion x).cutState A U = (c.fullDeletion x).cutState B U := by
  simp only [Cut.cutState, Cut.cutGram, rootAction_cutAmplitude_eq_of_agree c x U A B hRows]

/-- The two actual exterior cavity families stay fixed under the root
Haar action, before any reindexing or normalization of the row output. -/
theorem checkerboardGraphRootHaarAction_cutStates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (H U : Finset V) (h : H → Fin p) :
    let d := c.fullDeletion x
    let A := gaussianGraphRows z
    let A' := gaussianGraphRows (checkerboardGraphRootHaarAction c x hx s W z)
    d.cutState A' U = d.cutState A U ∧
      d.cutState (bornDefectRows A' H h) U = d.cutState (bornDefectRows A H h) U := by
  intro d A A'
  have hRows (v : V) (hv : v ≠ x) : A' v = A v := by
    funext a i
    simp only [A, A', gaussianGraphRows, checkerboardGraphRootHaarAction_off_root c x hx s W z v hv]
  have hDefect (v : V) (hv : v ≠ x) : bornDefectRows A' H h v = bornDefectRows A H h v := by
    funext a
    simp only [bornDefectRows, hRows v hv]
  exact ⟨rootAction_cutState_eq_of_agree c x U A' A hRows, rootAction_cutState_eq_of_agree c x U _ _ hDefect⟩

set_option maxHeartbeats 950000 in
/-- Evaluating the actual rectangular signed term on the rotated draw
is exactly the Haar probe integrand on the original draw. The scalar
trace and all three denominators are evaluated on that same draw. -/
theorem checkerboardGraphRootHaarAction_rectangular_signed (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (T T' T₀ : Matrix (RootJointInput c x D) (RootJointInput c x D) ℂ)
    (q : c.ContactCoordinate x D) :
    let y := checkerboardGraphRootHaarAction c x hx s W z
    let g := checkerboardSliceSample c x hx s (z x)
    let g₀ := checkerboardFullSample c x hx (z x)
    let H := numberedObservable q.1
    let F := indexedObservable q.2
    let P := FrontierHaar.bathLift (D ^ (c.profile x).2) H
    let X := deletionRowOutput (readRight (T - T') F) g
    let Y := deletionRowOutput (readRight T' F) g
    let d := (deletionRowOutput (partialTraceRight (T - T')) g).trace
    let r := (deletionRowOutput (partialTraceRight T) g).trace.re
    let r' := (deletionRowOutput (partialTraceRight T') g).trace.re
    let r₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
    checkerboardRectangularSignedTerm (checkerboardSliceSample c x hx s (y x))
      (checkerboardFullSample c x hx (y x)) T T' T₀ H F =
      (d * conj (checkerboardRootHaarReadout X P W) * checkerboardRootHaarReadout Y P W).re / (r * r₀ * r') := by
  intro y g g₀ H F P X Y d r r' r₀
  dsimp only [y, g, g₀, checkerboardRectangularSignedTerm, P, X, Y, d, r, r', r₀]
  simp_rw [checkerboardGraphRootHaarAction_slice_trace c x hx s W z,
    checkerboardGraphRootHaarAction_full_trace c x hx s W z,
    checkerboardGraphRootHaarAction_slice_output c x hx s W z,
    ← checkerboardRootHaarReadout_eq_conjugated]

/-- The signed term at a measured root with the root probes rotated by
one Haar unitary. The scalar factors retain their original row readouts. -/
def checkerboardRootHaarRectangularTerm {I J : Type*} [Fintype I] [Fintype J] {a a₀ b : ℕ}
    (g : Sample (Fin (a * b) × I)) (g₀ : Sample (Fin (a₀ * b) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix J J ℂ)
    (W : unitaryGroup (Fin (a * b)) ℂ) : ℝ :=
  let P := FrontierHaar.bathLift a H
  let X := deletionRowOutput (readRight (T - T') F) g
  let Y := deletionRowOutput (readRight T' F) g
  let d := (deletionRowOutput (partialTraceRight (T - T')) g).trace
  let r := (deletionRowOutput (partialTraceRight T) g).trace.re
  let r' := (deletionRowOutput (partialTraceRight T') g).trace.re
  let r₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
  (d * conj (checkerboardRootHaarReadout X P W) * checkerboardRootHaarReadout Y P W).re / (r * r₀ * r')

set_option maxHeartbeats 1300000 in
/-- The original weighted signed graph term on the genuinely rotated
Gaussian draw equals the fixed-exterior Haar integrand on the same
original draw. This identifies the unitary inserted in the paper with
an action preserving the actual graph Gaussian law. -/
theorem checkerboardGraphRootHaarAction_weighted_signed [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U U' : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p)
    (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (q : c.ContactCoordinate x D) :
    let s := h ⟨x, hxH⟩
    let y := checkerboardGraphRootHaarAction c x hx s W z
    let d := c.fullDeletion x
    let A := gaussianGraphRows z
    let B := bornDefectRows A H h
    let A₁ := gaussianGraphRows y
    let B₁ := bornDefectRows A₁ H h
    let X := checkerboardInsertion c x hx (activeGram B₁ x)
    let X₀ := checkerboardInsertion c x hx (activeGram A₁ x)
    let T := checkerboardChildMarginal c x hx (d.cutState B U)
    let T' := checkerboardChildMarginal c x hx (d.cutState B U')
    let T₀ := checkerboardChildMarginal c x hx (d.cutState A U)
    let g := checkerboardSliceSample c x hx s (z x)
    let g₀ := checkerboardFullSample c x hx (z x)
    bornTiltWeight A₁ H (U \ d.removed) h *
      checkerboardGraphSignedTerm c x X X₀ (d.cutState B₁ U) (d.cutState B₁ U')
        (d.cutState A₁ U) (c.contactCoordinateEquiv x hx q) =
    bornTiltWeight A H (U \ d.removed) h *
      checkerboardRootHaarRectangularTerm g g₀ T T' T₀ (numberedObservable q.1) (indexedObservable q.2) W := by
  intro s y d A B A₁ B₁ X X₀ T T' T₀ g g₀
  have hWeight : bornTiltWeight A₁ H (U \ d.removed) h = bornTiltWeight A H (U \ d.removed) h :=
    checkerboardGraphRootHaarAction_exteriorWeight c x hx s W z (NeZero.ne D) H U h
  have hCuts (L : Finset V) : d.cutState A₁ L = d.cutState A L ∧ d.cutState B₁ L = d.cutState B L :=
    checkerboardGraphRootHaarAction_cutStates c x hx s W z H L h
  rw [hWeight, (hCuts U).1, (hCuts U).2, (hCuts U').2]
  congr 1
  have hRect := checkerboardGraphSignedTerm_eq_sliceSample c x hx H U h hxH hxU y
    (d.cutState B U) (d.cutState B U') (d.cutState A U) q
  dsimp only at hRect
  change _ = checkerboardRootHaarRectangularTerm g g₀ T T' T₀
    (numberedObservable q.1) (indexedObservable q.2) W
  rw [hRect]
  exact checkerboardGraphRootHaarAction_rectangular_signed c x hx s W z T T' T₀ q

private theorem rootAction_groupedDensity_eq_of_agree (c : Cut G) (x : V) (U S : Finset V)
    (A B : SiteRows G D p) (hRows : ∀ v ≠ x, A v = B v) :
    (c.fullDeletion x).groupedDensity A U S = (c.fullDeletion x).groupedDensity B U S := by
  simp only [Cut.groupedDensity, Cut.augmentedState, Cut.augmentedGram, Cut.augmentedAmplitude,
    Cut.cutGram, rootAction_cutAmplitude_eq_of_agree c x U A B hRows]

/-- The root physical row rotation acts trivially on both augmented
child families. This also holds for overlapping root and spectator cuts. -/
theorem checkerboardGraphRootHaarAction_groupedDensities (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ) (z : gaussianGraphSamples G D p)
    (H U S : Finset V) (h : H → Fin p) :
    let d := c.fullDeletion x
    let A := gaussianGraphRows z
    let A' := gaussianGraphRows (checkerboardGraphRootHaarAction c x hx s W z)
    d.groupedDensity A' U S = d.groupedDensity A U S ∧
      d.groupedDensity (bornDefectRows A' H h) U S = d.groupedDensity (bornDefectRows A H h) U S := by
  intro d A A'
  have hRows (v : V) (hv : v ≠ x) : A' v = A v := by
    funext a i
    simp only [A, A', gaussianGraphRows, checkerboardGraphRootHaarAction_off_root c x hx s W z v hv]
  have hDefect (v : V) (hv : v ≠ x) : bornDefectRows A' H h v = bornDefectRows A H h v := by
    funext a
    simp only [bornDefectRows, hRows v hv]
  exact ⟨rootAction_groupedDensity_eq_of_agree c x U S A' A hRows,
    rootAction_groupedDensity_eq_of_agree c x U S _ _ hDefect⟩

set_option maxHeartbeats 900000 in
/-- For fixed choices of all root and spectator rotations, a single
law-preserving map acts on the original draw and realizes their
effects on the fresh root and on both actual grouped cavity families. -/
theorem checkerboardRootSpectatorJointRotation (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (s : Fin p) (W : unitaryGroup (Fin (RootRows c x D)) ℂ)
    (Q : ∀ v, checkerboardMixedSpectatorUnitary c x H D p v) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let P (v : d.AugmentedSite S) := checkerboardMixedSpectatorPair c x hx H h v (Q v)
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    let L₀ := d.familyMatrix S (fun v ↦ (P v).1.val) ⊗ₖ J
    let L := d.familyMatrix S (fun v ↦ (P v).2.val) ⊗ₖ J
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      (∀ z, R z x = checkerboardRootSliceAction c x hx s (star W) (z x)) ∧
      ∀ U, S ⊆ U → ∀ z,
        (d.groupedDensity (gaussianGraphRows (R z)) U S = L₀ * d.groupedDensity (gaussianGraphRows z) U S * L₀ᴴ) ∧
        d.groupedDensity (bornDefectRows (gaussianGraphRows (R z)) H h) U S =
          L * d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U S * Lᴴ := by
  intro d S P J L₀ L
  obtain ⟨R, hR, hRoot, hState⟩ := checkerboardMixedSpectatorJointRotation c x hx H h Q
  refine ⟨checkerboardGraphRootHaarAction c x hx s W ∘ R,
    (checkerboardGraphRootHaarAction_measurePreserving c x hx s W).comp hR, ?_, ?_⟩
  · intro z
    rw [Function.comp_apply, checkerboardGraphRootHaarAction_root, hRoot]
  · intro U hU z
    have hG := checkerboardGraphRootHaarAction_groupedDensities c x hx s W (R z) H U S h
    exact ⟨hG.1.trans (hState U hU z).1, hG.2.trans (hState U hU z).2⟩

end RootGraph

end PEPSProofs.ReadoutBorn

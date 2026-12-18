import PEPSProofs.CheckerboardStartingEndpoint

/-! Realize all endpoint probes of the weighted initial estimate by
rotating a single sample. Physical registers omitted from the numbered
rows are traced only after the joint density has been assembled. -/

open Matrix MeasureTheory
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (haarListOfFn)
open FrontierHaar FrontierTracelessBasis
open CheckerboardStar (endpointHaar startingHaarBound)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {c : Cut G} {black : V → Bool} {p : ℕ} {hp : 2 ≤ p}
variable {D : ℕ} [NeZero D] {hD : 1 < D}
local notation "Sites" => c.AugmentedSite c.selectedEndpoints
local notation "Rows" => c.FamilyRows c.selectedEndpoints D p

def cbStartLift (P : CBStartRowsAt hD c black hp) (W : cbStartSample P) :
    c.EndpointUnitaries c.selectedEndpoints D p := by
  classical
  exact fun v ↦ ⟨((1 : Matrix (Fin (P v).n) (Fin (P v).n) ℂ) ⊗ₖ (W v).val).submatrix
    (P v).pack (P v).pack, Matrix.submatrix_equiv_mem_unitary.mpr
      (Matrix.kronecker_mem_unitary (one_mem _) (W v).prop)⟩

theorem cbStart_local_probe (P : CBStartRowsAt hD c black hp) (W : cbStartSample P) (v : Sites)
    (j : c.SelectedEdge → Direction D) :
    let R := (cbStartLift P W v).val
    let y := P v
    let ℓ := y.dir (c.selectedCoordinateNumberingAt j v)
    Rᴴ * c.nativeLiftedObservableAt p hp v j * R =
      ((1 : Matrix (Fin y.n) (Fin y.n) ℂ) ⊗ₖ y.E.rotated ℓ ((W v)⁻¹)).submatrix y.pack y.pack := by
  classical
  intro R y ℓ
  let I := (1 : Matrix (Fin y.n) (Fin y.n) ℂ)
  have hprobe : c.nativeLiftedObservableAt p hp v j =
      (I ⊗ₖ bathLift y.E.bath (y.E.observable ℓ)).submatrix y.pack y.pack :=
    Matrix.ext (y.probe j)
  have he : Rᴴ = ((I ⊗ₖ (W v).val)ᴴ).submatrix y.pack y.pack := rfl
  rw [hprobe, he]
  change _ * ((I ⊗ₖ (W v).val).submatrix y.pack y.pack) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [I, Matrix.conjTranspose_one, Matrix.one_mul, Endpoint.rotated,
    show ((W v)⁻¹).val = star (W v).val from rfl, star_star]
  rfl

theorem cbStart_discard_identity (P : CBStartRowsAt hD c black hp) (a b : Rows) :
    (∏ v : Sites, (1 : Matrix (Fin (P v).n) (Fin (P v).n) ℂ)
      ((P v).pack (a v)).1 ((P v).pack (b v)).1) =
      (1 : Matrix (cbStartDiscard P) (cbStartDiscard P) ℂ)
        (cbStartIndex P a).2 (cbStartIndex P b).2 := by
  classical
  let u := (cbStartIndex P a).2
  let w := (cbStartIndex P b).2
  change (∏ v : Sites, (1 : Matrix (Fin (P v).n) (Fin (P v).n) ℂ) (u v) (w v)) =
    (1 : Matrix (cbStartDiscard P) (cbStartDiscard P) ℂ) u w
  by_cases hw : u = w
  · rw [hw, Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun _ _ ↦ Matrix.one_apply_eq _
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hw
    rw [Matrix.one_apply_ne hw]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Matrix.one_apply_ne hv)

theorem cbStart_numbered_entry (P : CBStartRowsAt hD c black hp) (W : cbStartSample P)
    (j : c.SelectedEdge → Direction D) (a b : Rows) :
    let R := c.selectedCoordinateNumberingAt j
    let X := boundaryRotatedObservable (cbStartList P) (cbStartQ P W) (cbStartDirection P j)
    X (cbStartIndex P a).1 (cbStartIndex P b).1 =
      ∏ v : Sites, (P v).E.rotated ((P v).dir (R v)) ((W v)⁻¹)
        ((P v).pack (a v)).2 ((P v).pack (b v)).2 := by
  intro R X
  let U := fun v : Sites ↦ (P v).E.rotated ((P v).dir (R v)) ((W v)⁻¹)
    ((P v).pack (a v)).2 ((P v).pack (b v)).2
  refine Eq.trans ?_ (c.selectedSiteOrder.prod_comp U)
  exact checkerboardNumberedAdjointProbe_entry (cbStartFamily P)
    (fun i ↦ W (c.selectedSiteOrder i)) (fun i ↦ (P (c.selectedSiteOrder i)).dir (R (c.selectedSiteOrder i)))
    (fun i ↦ ((P (c.selectedSiteOrder i)).pack (a (c.selectedSiteOrder i))).2)
    (fun i ↦ ((P (c.selectedSiteOrder i)).pack (b (c.selectedSiteOrder i))).2)

def cbStartRotation (P : CBStartRowsAt hD c black hp) (W : cbStartSample P) :=
  c.familyMatrix c.selectedEndpoints (fun v ↦ (cbStartLift P W v).val)

def cbStartProbe (hp : 2 ≤ p) (c : Cut G) (j : c.SelectedEdge → Direction D) :=
  c.familyMatrix c.selectedEndpoints (fun v ↦ c.nativeLiftedObservableAt p hp v j)

theorem cbStart_matrix (P : CBStartRowsAt hD c black hp) (W : cbStartSample P)
    (j : c.SelectedEdge → Direction D) :
    let R := cbStartRotation P W
    let X := boundaryRotatedObservable (cbStartList P) (cbStartQ P W) (cbStartDirection P j)
    Rᴴ * cbStartProbe hp c j * R =
      (X ⊗ₖ (1 : Matrix (cbStartDiscard P) (cbStartDiscard P) ℂ)).submatrix
        (cbStartIndex P) (cbStartIndex P) := by
  classical
  dsimp only [cbStartRotation, cbStartProbe]
  rw [Cut.familyMatrix_conjTranspose, Cut.familyMatrix_mul, Cut.familyMatrix_mul]
  apply Matrix.ext
  intro a b
  simp only [Cut.familyMatrix, Matrix.of_apply, cbStart_local_probe, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Finset.prod_mul_distrib, cbStart_discard_identity]
  rw [cbStart_numbered_entry, mul_comm]

def cbStartDensity (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.FamilyRows c.selectedEndpoints D p) (c.FamilyRows c.selectedEndpoints D p) ℂ :=
  partialTraceRight (c.groupedDensity A U c.selectedEndpoints)

def cbStartCompressed (P : CBStartRowsAt hD c black hp) (A : SiteRows G D p) (U : Finset V) :
    BoundaryMatrix (cbStartList P) :=
  partialTraceRight ((cbStartDensity c A U).submatrix (cbStartIndex P).symm (cbStartIndex P).symm)

theorem cbStart_native_trace (hp : 2 ≤ p) (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (hU : c.selectedEndpoints ⊆ U) (j : c.SelectedEdge → Direction D) :
    (c.selectedState A U * c.selectedProduct j).trace = (cbStartDensity c A U * cbStartProbe hp c j).trace := by
  rw [← c.cutBoundaryCoordinate_eq_observed p hp A U hU j,
    c.boundaryObservable_eq_nativeAt (D := D) p hp j, Cut.cutBoundaryDensityAt,
    Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]
  rfl

theorem cbStart_compressed_trace (P : CBStartRowsAt hD c black hp) (W : cbStartSample P)
    (A : SiteRows G D p) (U : Finset V) (j : c.SelectedEdge → Direction D) :
    let R := cbStartRotation P W
    let X := boundaryRotatedObservable (cbStartList P) (cbStartQ P W) (cbStartDirection P j)
    (R * cbStartDensity c A U * Rᴴ * cbStartProbe hp c j).trace =
      (cbStartCompressed P A U * X).trace := by
  classical
  intro R X
  let e := cbStartIndex P
  let Y := X ⊗ₖ (1 : Matrix (cbStartDiscard P) (cbStartDiscard P) ℂ)
  have hm : Rᴴ * cbStartProbe hp c j * R = Y.submatrix e e := cbStart_matrix P W j
  rw [checkerboardTrace_move_conjugation, hm, cbStartCompressed, Matrix.trace_partialTraceRight_mul]
  let A₀ := cbStartDensity c A U
  have ht := Matrix.trace_submatrix_equiv e (A₀.submatrix e.symm e.symm * Y)
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_submatrix] at ht
  have ha : A₀.submatrix (e.symm ∘ e) (e.symm ∘ e) = A₀ := by ext; simp
  rw [ha] at ht
  exact ht

theorem cbStart_rotated_energy (P : CBStartRowsAt hD c black hp) (W : cbStartSample P)
    (A B : SiteRows G D p) (U : Finset V) (hU : c.selectedEndpoints ⊆ U)
    (hRot : let R := cbStartRotation P W
      cbStartDensity c B U = R * cbStartDensity c A U * Rᴴ) :
    c.observedProfileEnergy B U = boundaryEnergy (cbStartList P) (cbStartCompressed P A U) (cbStartQ P W) := by
  rw [boundaryEnergy_eq_sum_trace, ← (cbStartDirection P).sum_comp, Cut.observedProfileEnergy]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cbStart_native_trace hp c B U hU, hRot, cbStart_compressed_trace]

set_option maxHeartbeats 1000000 in
/-- The reference and the projected network are evaluated on one draw.
The same transformation preserves the full-network Born weight while
rotating the readout on any region containing the selected endpoints. -/
theorem cbStart_realization (P : CBStartRowsAt hD c black hp) (Q : BoundarySample (cbStartList P))
    (H : Finset V) (h : H → Fin p) (hH : ∀ v ∈ H, black v = true)
    (U : Finset V) (hU : c.selectedEndpoints ⊆ U) :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      (∀ z x, x ∉ c.selectedEndpoints → R z x = z x) ∧
      ∀ z, let A := gaussianGraphRows z
           let A' := gaussianGraphRows (R z)
           bornTiltWeight A' H (Finset.univ \ c.removed) h = bornTiltWeight A H (Finset.univ \ c.removed) h ∧
           c.observedProfileEnergy (bornDefectRows A' H h) U =
             boundaryEnergy (cbStartList P) (cbStartCompressed P (bornDefectRows A H h) U) Q := by
  classical
  obtain ⟨W, rfl⟩ := cbStartQ_surjective P Q
  let L := cbStartLift P W
  have hW (v : Sites) (A : SiteRows G D p) :
      bornDefectRows (c.rotatedEndpointRows v.val (L v).val A) H h =
        c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h) :=
    checkerboard_starting_commute c v.val H h (L v).val
      (fun hv ↦ (P v).repeatRows (hH _ hv) (W v).val) A
  obtain ⟨R, hR, hfix, hc⟩ := checkerboardFamilyRotation_cutTraces c c.selectedEndpoints H h L L hW
  refine ⟨R, hR, hfix, ?_⟩
  intro z A A'
  constructor
  · have hTr := hc Finset.univ (Finset.subset_univ _) z
    dsimp only at hTr
    rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) c,
      partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) c, hTr.1, hTr.2.1]
  · apply cbStart_rotated_energy P W _ _ U hU
    have hState := (hc U hU z).2.2.2
    let J := (1 : Matrix (c.ExteriorLabels c.selectedEndpoints D) (c.ExteriorLabels c.selectedEndpoints D) ℂ)
    have hu : Jᴴ * J = 1 := by simp [J]
    unfold cbStartDensity
    rw [hState]
    exact Matrix.partialTraceRight_kronecker_conj_of_right_isometry (cbStartRotation P W) J hu _

end PEPSProofs.ReadoutBorn

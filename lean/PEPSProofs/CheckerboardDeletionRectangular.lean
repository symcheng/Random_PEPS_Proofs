import PEPSProofs.CheckerboardDeletionIdentity
import PEPSProofs.FrontierContactCoordinates
import PEPSProofs.ReadoutWickCentered

/-! Exchange the graph labels in `fd:eq:checker6delete` for the root
input, selected output, traced bath, and retained spectator labels. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Kronecker Matrix

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (bathChannel bathChannel_apply gaussianBathRows)

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev Fresh (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev Spectator (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev Output (c : Cut G) (x : V) (D : ℕ) := c.RootSelectedEdge x → Fin D
private abbrev Traced (c : Cut G) (x : V) (D : ℕ) := c.RootTracedEdge x → Fin D

/-- Trace the unused spectator labels of a full child boundary after
ordering its surviving labels as the new root inputs P and spectators R. -/
def checkerboardChildMarginal (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    Matrix (Fresh c x D × Spectator c x D) (Fresh c x D × Spectator c x D) ℂ :=
  let e := (c.childMarginalIndex (D := D) x).trans (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm
  Matrix.partialTraceRight (K.submatrix e e)

theorem checkerboardChildMarginal_cutState (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U) = c.contactInput x hx A U :=
  (c.selectedState_child_order x hx A U).symm

theorem checkerboardChildMarginal_sub (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (K L : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    checkerboardChildMarginal c x hx (K - L) =
      checkerboardChildMarginal c x hx K - checkerboardChildMarginal c x hx L := by
  ext i j
  simp [checkerboardChildMarginal, Matrix.partialTraceRight_apply, Finset.sum_sub_distrib]

private theorem selectedParentMarginal_reindex (c : Cut G) (x : V)
    (Y : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ) :
    (Matrix.partialTraceRight (Y.submatrix c.splitBoundary.symm c.splitBoundary.symm)).submatrix
        (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm =
      Matrix.partialTraceRight (Y.submatrix
        ((c.splitParentBoundary x).symm ∘ c.parentMarginalIndex x)
        ((c.splitParentBoundary x).symm ∘ c.parentMarginalIndex x)) := by
  let : Fintype (Traced c x D × (c.OtherTracedEdge x → Fin D)) := instFintypeProd _ _
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply, Function.comp_apply]
  rw [← (c.splitTracedFrontier x).symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [c.parentBoundary_separate, c.parentBoundary_separate]
  rfl

set_option maxHeartbeats 1200000 in
/-- The original unnormalized insertion is precisely the rectangular root
channel on the child's P × R marginal, with every old traced leg removed. -/
theorem checkerboardInsertion_eq_rectangular (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hxU : x ∈ U)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    (checkerboardInsertion c x hx (activeGram A x) K).submatrix
        (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm =
      Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A)))
        (checkerboardChildMarginal c x hx K) := by
  let d := c.fullDeletion x
  let hd : d.removed = insert x c.removed := rfl
  let Y := c.glueKernel d x hx hd (activityOperators A U x) K
  let M := K.submatrix (c.splitChildBoundary d x hx hd).symm (c.splitChildBoundary d x hx hd).symm
  have hY : c.glueKernel d x hx hd (activeGram A x) K = Y := by
    simp only [Y, activityOperators, hxU, ite_true]
  change (Matrix.partialTraceRight
    ((c.glueKernel d x hx hd (activeGram A x) K).submatrix c.splitBoundary.symm c.splitBoundary.symm)).submatrix
      (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm = _
  rw [hY, selectedParentMarginal_reindex, ← Matrix.submatrix_submatrix,
    show Y.submatrix (c.splitParentBoundary x).symm (c.splitParentBoundary x).symm =
      Matrix.tensorMapId (bathChannel (c.rootChannelRows x hx A U)) M from
      c.glueKernel_eq_bathChannel d x hx hd A U K,
    c.tensorMapId_selected_for_cut, c.selectedRootBath_active x hx A U hxU]
  rfl

/-- A measured root retains just its prescribed physical slice. -/
def checkerboardSliceRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (s : Fin p) : Matrix (Output c x D × Traced c x D) (Fresh c x D) ℂ :=
  Matrix.of fun r i ↦ conj (A x s (c.rootLocalLabels x hx ((c.splitRootSelection x).symm r) i))

omit [Fintype V] in
/-- At an unmeasured root the ordinary physical row family is unchanged. -/
theorem checkerboard_unmeasuredRoot_gram (A : SiteRows G D p) (H : Finset V) (h : H → Fin p)
    (x : V) (hxH : x ∉ H) :
    activeGram (bornDefectRows A H h) x = activeGram A x := by
  simp only [activeGram, bornDefectRows, dite_eq_right hxH]

/-- In the projected history, the repeated physical rows implement a
single bath slice, with no remaining factor of the physical dimension. -/
theorem checkerboardDefectRows_bathChannel (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H : Finset V) (h : H → Fin p) (hxH : x ∈ H) :
    bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx (bornDefectRows A H h))) =
      bathChannel (checkerboardSliceRows c x hx A (h ⟨x, hxH⟩)) := by
  apply LinearMap.ext
  intro K
  ext i j
  let L := checkerboardSliceRows c x hx A (h ⟨x, hxH⟩)
  let s : ℂ := (Real.sqrt (p : ℝ) : ℂ)⁻¹
  have hp : 0 < p := (h ⟨x, hxH⟩).isLt |> Nat.zero_lt_of_lt
  have hs : conj s = s := by simp [s]
  have hpℂ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsq : (p : ℂ) * (s * s) = 1 := by
    have hs' : s * s = (p : ℂ)⁻¹ := by
      dsimp only [s]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    rw [hs', mul_inv_cancel₀ hpℂ]
  have hEntry (o : Output c x D) (t : Traced c x D) (a : Fin p) (b : Fresh c x D) :
      c.selectedRootRows x (c.activeRootChannelRows x hx (bornDefectRows A H h)) (o, (t, a)) b =
        s * L (o, t) b := by
    simp only [Cut.selectedRootRows, Cut.activeRootChannelRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      bornDefectRows, dite_eq_left hxH, L, checkerboardSliceRows, s]
  change _ = bathChannel L K i j
  rw [bathChannel_apply, bathChannel_apply]
  simp_rw [Fintype.sum_prod_type, hEntry, map_mul, hs,
    show ∀ (u v w : ℂ), s * u * v * (s * w) = (s * s) * (u * v * w) by intros; ring,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (s * s) (p : ℂ), hsq, one_mul]

private def rowBathIndex (a b : ℕ) : Fin b × Fin a ≃ Fin (a * b) :=
  (Equiv.prodComm (Fin b) (Fin a)).trans finProdFinEquiv

private def tracedBathIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) (D : ℕ) :
    Fin (D ^ (c.profile x).2) ≃ Traced c x D :=
  (finCongr (Nat.one_mul _).symm).trans
    ((c.rootBathNumberingAt x hx D 1).trans (Equiv.prodUnique _ (Fin 1)))

private def fullRectangularRows (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    Fin ((p * D ^ (c.profile x).2) * D ^ (c.profile x).1) ≃
      (Output c x D × (Traced c x D × Fin p)) :=
  (rowBathIndex _ _).symm.trans
    ((c.rootSelectedNumberingAt x hx D).prodCongr (c.rootBathNumberingAt x hx D p))

private def physicalRectangularRows (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    Fin p × Fin (D ^ (c.profile x).2 * D ^ (c.profile x).1) ≃
      (Output c x D × (Traced c x D × Fin p)) :=
  ((Equiv.refl _).prodCongr ((rowBathIndex _ _).symm.trans
    ((c.rootSelectedNumberingAt x hx D).prodCongr (tracedBathIndex c x hx D)))).trans
      ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _))

/-- All physical rows of the actual root, numbered by the root output and bath. -/
def checkerboardFullSample (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSiteSample G D p x) :=
  c.numberedContactSample x hx (fullRectangularRows c x hx D p) z

private def checkerboardPhysicalIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    (Fin ((p * D ^ (c.profile x).2) * D ^ (c.profile x).1) × Fresh c x D) ≃
      (Fin p × (Fin (D ^ (c.profile x).2 * D ^ (c.profile x).1) × Fresh c x D)) :=
  (((fullRectangularRows c x hx D p).trans (physicalRectangularRows c x hx D p).symm).prodCongr
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- The physical slice is extracted from the same numbered sample used by
the fully traced readout, rather than sampled separately. -/
def checkerboardSliceSample (c : Cut G) (x : V) (hx : x ∉ c.removed) (s : Fin p)
    (z : gaussianGraphSiteSample G D p x) :=
  closedRowBlock s (reindexSample (checkerboardPhysicalIndex c x hx D p) (checkerboardFullSample c x hx z))

theorem checkerboardFullSample_measurePreserving (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    MeasurePreserving (checkerboardFullSample (D := D) (p := p) c x hx) (gaussianGraphSiteLaw G D p x)
      (law (Fin ((p * D ^ (c.profile x).2) * D ^ (c.profile x).1) × Fresh c x D)) :=
  c.numberedContactSample_measurePreserving x hx (fullRectangularRows c x hx D p)

theorem checkerboardSliceSample_measurePreserving (c : Cut G) (x : V) (hx : x ∉ c.removed) (s : Fin p) :
    MeasurePreserving (checkerboardSliceSample (D := D) c x hx s) (gaussianGraphSiteLaw G D p x)
      (law (Fin (D ^ (c.profile x).2 * D ^ (c.profile x).1) × Fresh c x D)) :=
  (closedRowBlock_measurePreserving s).comp
    ((reindexSample_measurePreserving (checkerboardPhysicalIndex c x hx D p)).comp
      (checkerboardFullSample_measurePreserving c x hx))

theorem checkerboardFullSample_independent (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    MeasurePreserving (fun z : gaussianGraphSamples G D p ↦
      ((gaussianGraphSplit G D p x z).1, checkerboardFullSample c x hx (z x)))
      (gaussianGraphLaw G D p) ((gaussianGraphOutsideLaw G D p x).prod
        (law (Fin ((p * D ^ (c.profile x).2) * D ^ (c.profile x).1) × Fresh c x D))) :=
  c.numberedContactSample_independent x hx (fullRectangularRows c x hx D p)

/-- The incoming cut marginal depends only on the exterior coordinates,
including when some of the remaining sites carry prescribed outcomes. -/
theorem checkerboardChildMarginal_congr_off_root (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A A' : SiteRows G D p) (U : Finset V) (hA : ∀ v ≠ x, A v = A' v) :
    checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U) =
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A' U) := by
  rw [checkerboardChildMarginal_cutState, checkerboardChildMarginal_cutState, Cut.contactInput,
    Cut.contactInput]
  have hEq : (c.fullDeletion x).selectedState A U = (c.fullDeletion x).selectedState A' U := by
    apply Cut.selectedState_congr _ _ (fun _ ↦ Iff.rfl)
    exact fun v ↦ hA v.val (fun e ↦ v.property (e.symm ▸ Finset.mem_insert_self x c.removed))
  rw [hEq]

private theorem numberedRootCoordinate {k : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (rows : Fin k ≃ Output c x D × (Traced c x D × Fin p))
    (z : gaussianGraphSiteSample G D p x) (r : Fin k) (i : Fresh c x D) :
    coordinate (r, i) (c.numberedContactSample x hx rows z) =
      coordinate (c.selectedRootSampleIndex x hx (rows r, i)) (c.endpointSampleIsometry ⟨x, hx⟩ z) := by
  simp only [Cut.numberedContactSample, coordinate_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_symm, Equiv.prodCongr_apply]
  rfl

set_option maxHeartbeats 1600000 in
/-- The measured root is the physical slice of the original Gaussian
matrix, with its traced virtual labels as its only bath. -/
theorem checkerboardSliceRows_eq_numbered [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (z : gaussianGraphSamples G D p) :
    let b := D ^ (c.profile x).1
    let a := D ^ (c.profile x).2
    let e := (c.rootSelectedNumberingAt x hx D).prodCongr (tracedBathIndex c x hx D)
    (checkerboardSliceRows c x hx (gaussianGraphRows z) s).submatrix e id =
      Real.sqrt (a * b : ℕ) • gaussianBathRows (checkerboardSliceSample c x hx s (z x)) := by
  intro b a e
  have hk : 0 < a * b := by
    have hD := NeZero.pos D
    dsimp only [a, b]
    positivity
  have hp := Nat.zero_lt_of_lt s.isLt
  ext r i
  have hEntry (o : Output c x D) (t : Traced c x D) :
      checkerboardSliceRows c x hx (gaussianGraphRows z) s (o, t) i =
        coordinate (c.selectedRootSampleIndex x hx ((o, (t, s)), i))
          (c.endpointSampleIsometry ⟨x, hx⟩ (z x)) := by
    have h := c.selectedRootRows_gaussian_coordinate x hx z (o, (t, s)) i
    change (↑(Real.sqrt (p : ℝ)) : ℂ)⁻¹ * checkerboardSliceRows c x hx (gaussianGraphRows z) s (o, t) i = _ at h
    exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)))) h
  have hCoordinate : coordinate (rowBathIndex a b r, i) (checkerboardSliceSample c x hx s (z x)) =
      coordinate (c.selectedRootSampleIndex x hx (((e r).1, ((e r).2, s)), i))
        (c.endpointSampleIsometry ⟨x, hx⟩ (z x)) := by
    rw [checkerboardSliceSample, coordinate_closedRowBlock, coordinate_reindexSample]
    change coordinate (((fullRectangularRows c x hx D p).symm
      (physicalRectangularRows c x hx D p (s, rowBathIndex a b r))), i)
        (c.numberedContactSample x hx (fullRectangularRows c x hx D p) (z x)) = _
    rw [numberedRootCoordinate, Equiv.apply_symm_apply]
    simp [physicalRectangularRows, e, a, b]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, gaussianBathRows, smul_smul, deletionGaussianRows]
  change checkerboardSliceRows c x hx (gaussianGraphRows z) s (e r) i =
    (Real.sqrt (a * b : ℕ) * (Real.sqrt (a * b : ℕ))⁻¹) •
      coordinate (rowBathIndex a b r, i) (checkerboardSliceSample c x hx s (z x))
  rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne', one_smul, hCoordinate]
  exact hEntry _ _

private theorem rectangularOutput_reindex_scale {I O E B F S : Type*}
    [Fintype I] [Fintype B] [Fintype F] (out : E ≃ O) (bath : F ≃ B)
    (L : Matrix (O × B) I ℂ) (L' : Matrix (E × F) I ℂ) (t : ℝ)
    (hL : L.submatrix (out.prodCongr bath) id = t • L')
    (T : Matrix (I × S) (I × S) ℂ) :
    (Matrix.tensorMapId (bathChannel L) T).submatrix
        (out.prodCongr (Equiv.refl S)) (out.prodCongr (Equiv.refl S)) =
      (t * t) • Matrix.tensorMapId (bathChannel L') T := by
  have hTransport (K : Matrix I I ℂ) :
      (bathChannel L K).submatrix out out = bathChannel (L.submatrix (out.prodCongr bath) id) K := by
    ext i j
    simp only [Matrix.submatrix_apply, bathChannel_apply, Equiv.prodCongr_apply, Prod.map_apply, id_eq]
    exact (bath.sum_comp fun b ↦ ∑ r : I, ∑ s : I, L (out i, b) s * K s r * conj (L (out j, b) r)).symm
  have hScale (K : Matrix I I ℂ) :
      (bathChannel L K).submatrix out out = (t * t) • bathChannel L' K := by
    rw [hTransport, hL]
    change Matrix.partialTraceRight ((t • L') * K * (t • L')ᴴ) =
      (t * t) • Matrix.partialTraceRight (L' * K * L'ᴴ)
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.partialTraceRight_real_smul]
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.tensorMapId_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  exact congrFun (congrFun (hScale (Matrix.bipartiteSlice T r s)) i) j

private theorem fullAmplitudeScale_sq {p a b : ℕ} (hp : p ≠ 0) :
    ((Real.sqrt p)⁻¹ * Real.sqrt ((p * a) * b : ℕ)) *
      ((Real.sqrt p)⁻¹ * Real.sqrt ((p * a) * b : ℕ)) = (a * b : ℕ) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p),
    Real.mul_self_sqrt (Nat.cast_nonneg ((p * a) * b)), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    mul_assoc (p : ℝ), ← mul_assoc, inv_mul_cancel₀ hp', one_mul]

set_option maxHeartbeats 1400000 in
/-- The fully traced root uses all physical rows. Passing from the
physical normalization to the rectangular normalization introduces
exactly one bond factor per exposed root leg. -/
theorem checkerboardInsertion_eq_fullSample [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) (hxU : x ∈ U)
    (z : gaussianGraphSamples G D p)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    let b := D ^ (c.profile x).1
    let a := D ^ (c.profile x).2
    let out := c.rootSelectedNumberingAt x hx D
    let e := (out.prodCongr (Equiv.refl (Spectator c x D))).trans (c.splitSelectedFrontier x).symm
    (checkerboardInsertion c x hx (activeGram (gaussianGraphRows z) x) K).submatrix e e =
      (↑(a * b : ℕ) : ℝ) • Matrix.tensorMapId
        (bathChannel (gaussianBathRows (checkerboardFullSample c x hx (z x))))
        (checkerboardChildMarginal c x hx K) := by
  intro b a out e
  let e' := out.prodCongr (Equiv.refl (Spectator c x D))
  have hk : 0 < (p * a) * b := by
    have := NeZero.pos D
    have := NeZero.pos p
    dsimp only [a, b]
    positivity
  change ((checkerboardInsertion c x hx (activeGram (gaussianGraphRows z) x) K).submatrix
    (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm).submatrix e' e' = _
  rw [checkerboardInsertion_eq_rectangular c x hx (gaussianGraphRows z) U hxU K]
  have h := c.numberedRootOutput_eq_gaussian hk x hx out (c.rootBathNumberingAt x hx D p) z
    (checkerboardChildMarginal c x hx K)
  dsimp only at h
  rw [fullAmplitudeScale_sq (NeZero.ne p)] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- At a projected root the rectangular channel uses one physical slice
of the full draw. Its bond normalization is the same as the traced channel's. -/
theorem checkerboardInsertion_eq_sliceSample [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    let A := gaussianGraphRows z
    let b := D ^ (c.profile x).1
    let a := D ^ (c.profile x).2
    let out := c.rootSelectedNumberingAt x hx D
    let e := (out.prodCongr (Equiv.refl (Spectator c x D))).trans (c.splitSelectedFrontier x).symm
    (checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x) K).submatrix e e =
      (↑(a * b : ℕ) : ℝ) • Matrix.tensorMapId
        (bathChannel (gaussianBathRows (checkerboardSliceSample c x hx (h ⟨x, hxH⟩) (z x))))
        (checkerboardChildMarginal c x hx K) := by
  intro A b a out e
  let e' := out.prodCongr (Equiv.refl (Spectator c x D))
  change ((checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x) K).submatrix
    (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm).submatrix e' e' = _
  rw [checkerboardInsertion_eq_rectangular c x hx (bornDefectRows A H h) U hxU K,
    checkerboardDefectRows_bathChannel c x hx A H h hxH]
  have hRows := checkerboardSliceRows_eq_numbered c x hx (h ⟨x, hxH⟩) z
  have hMap := rectangularOutput_reindex_scale out (tracedBathIndex c x hx D) _ _
    (Real.sqrt (a * b : ℕ)) hRows (checkerboardChildMarginal c x hx K)
  exact hMap.trans (by rw [Real.mul_self_sqrt (Nat.cast_nonneg (a * b))])

open FrontierTracelessBasis (numberedObservable)
open FrontierFive (indexedObservable)

set_option maxHeartbeats 1200000 in
/-- The product traceless pairing is transported with the same numbering
as the rectangular output, including every retained spectator coordinate. -/
theorem checkerboardCoordinate_eq_rectangular (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (q : c.ContactCoordinate x D) (Y : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ) :
    let out := c.rootSelectedNumberingAt x hx D
    let e := (out.prodCongr (Equiv.refl (Spectator c x D))).trans (c.splitSelectedFrontier x).symm
    checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) Y =
      (Y.submatrix e e * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace := by
  intro out e
  change (Y * c.selectedProduct (c.contactCoordinateEquiv x hx q)).trace = _
  rw [← c.contactCoordinateLinear_eq_selected x hx q Y, c.contactCoordinateLinear_apply]
  rfl

private theorem trace_from_scaled_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (Z : Matrix I I ℂ) (Y : Matrix J J ℂ) (r : ℝ)
    (h : Z.submatrix e e = r • Y) : Z.trace.re = r * Y.trace.re := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_submatrix_equiv, Matrix.trace_smul, Complex.real_smul] at ht
  exact (congrArg Complex.re ht).trans (Complex.re_ofReal_mul _ _)

set_option maxHeartbeats 1400000 in
/-- The fully traced normalization readout depends only on the fresh
input marginal, with the same bond factor as the projected readings. -/
theorem checkerboardInsertion_trace_fullSample [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) (hxU : x ∈ U)
    (z : gaussianGraphSamples G D p)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    let b := D ^ (c.profile x).1
    let a := D ^ (c.profile x).2
    (checkerboardInsertion c x hx (activeGram (gaussianGraphRows z) x) K).trace.re =
      (↑(a * b : ℕ) : ℝ) * gaussianProbeTrace (Matrix.partialTraceRight (checkerboardChildMarginal c x hx K))ᵀ
        (checkerboardFullSample c x hx (z x)) := by
  intro b a
  let e := ((c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (Spectator c x D))).trans
    (c.splitSelectedFrontier x).symm
  have hk : 0 < (p * a) * b := by
    have := NeZero.pos D
    have := NeZero.pos p
    dsimp only [a, b]
    positivity
  rw [← Cut.trace_gaussianBathRows_tensorMap hk (checkerboardChildMarginal c x hx K)]
  exact trace_from_scaled_reindex e _ _ _ (checkerboardInsertion_eq_fullSample c x hx U hxU z K)

set_option maxHeartbeats 1400000 in
/-- The projected scalar readout uses the same measured slice as its
rectangular output. This applies to signed input differences as well. -/
theorem checkerboardInsertion_trace_sliceSample [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p)
    (K : Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ) :
    let A := gaussianGraphRows z
    let b := D ^ (c.profile x).1
    let a := D ^ (c.profile x).2
    (checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x) K).trace.re =
      (↑(a * b : ℕ) : ℝ) * gaussianProbeTrace (Matrix.partialTraceRight (checkerboardChildMarginal c x hx K))ᵀ
        (checkerboardSliceSample c x hx (h ⟨x, hxH⟩) (z x)) := by
  intro A b a
  let e := ((c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (Spectator c x D))).trans
    (c.splitSelectedFrontier x).symm
  have hk : 0 < a * b := by
    have := NeZero.pos D
    dsimp only [a, b]
    positivity
  rw [← Cut.trace_gaussianBathRows_tensorMap hk (checkerboardChildMarginal c x hx K)]
  exact trace_from_scaled_reindex e _ _ _
    (checkerboardInsertion_eq_sliceSample c x hx H U h hxH hxU z K)

/-- Changing the common row normalization of the projected and fully
traced channels leaves the signed weighted deletion term unchanged. -/
theorem checkerboardSignedTerm_scale (r w z z₀ : ℝ) (m d b z' : ℂ)
    (hr : r ≠ 0) (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) :
    w / ((r * z) * (r * z₀)) *
        Complex.normSq ((r : ℂ) * m - ((r : ℂ) * d) * (((r : ℂ) * b) / ((r : ℂ) * z'))) =
      w / (z * z₀) * Complex.normSq (m - d * (b / z')) := by
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr),
    mul_assoc (r : ℂ) d (b / z'), ← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp [hr, hz, hz₀]

set_option maxHeartbeats 1400000 in
/-- The local mixed Wick contraction with one raw pair and two centered
pairs. The two cyclic matchings are the ordered terms in the signed
checkerboard cubic moment. -/
theorem checkerboard_mixedWick_threePairs {I : Type*} [Fintype I] [DecidableEq I]
    (a b : Fin 3 → I) :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    (∫ g, (coordinate (a 0) g * conj (coordinate (b 0) g)) *
      wickCenteredPair (a 1) (b 1) g * wickCenteredPair (a 2) (b 2) g ∂law I) =
      wickMatchingWeight a b τ + wickMatchingWeight a b τ⁻¹ +
      wickDelta (a 0) (b 0) *
        wickMatchingWeight (fun i : Fin 2 ↦ a i.succ) (fun i : Fin 2 ↦ b i.succ) (Equiv.swap 0 1) := by
  intro τ
  let c (i : Fin 3) (g : Sample I) := wickCenteredPair (a i) (b i) g
  have hExpand (g : Sample I) :
      (coordinate (a 0) g * conj (coordinate (b 0) g)) * c 1 g * c 2 g =
        (∏ i : Fin 3, c i g) +
          wickDelta (a 0) (b 0) * ∏ i : Fin 2, c i.succ g := by
    simp only [Fin.prod_univ_succ, show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      c, wickCenteredPair]
    ring
  change (∫ g, (coordinate (a 0) g * conj (coordinate (b 0) g)) * c 1 g * c 2 g ∂law I) = _
  simp_rw [hExpand]
  rw [integral_add (wickCenteredProduct_integrable a b) (Integrable.const_mul
    (wickCenteredProduct_integrable (fun i : Fin 2 ↦ a i.succ) (fun i : Fin 2 ↦ b i.succ)) _),
    integral_const_mul, wickCenteredProduct_moment, wickCenteredProduct_moment,
    ← Finset.sum_filter, ← Finset.sum_filter]
  have h3 : (Finset.univ.filter fun e : Equiv.Perm (Fin 3) ↦ e.support = Finset.univ) = {τ, τ⁻¹} := by
    decide +kernel
  have h2 : (Finset.univ.filter fun e : Equiv.Perm (Fin 2) ↦ e.support = Finset.univ) =
      {Equiv.swap 0 1} := by
    decide +kernel
  rw [h3, h2, Finset.sum_insert (by decide : τ ∉ ({τ⁻¹} : Finset (Equiv.Perm (Fin 3)))),
    Finset.sum_singleton, Finset.sum_singleton]

end

end PEPSProofs.ReadoutBorn

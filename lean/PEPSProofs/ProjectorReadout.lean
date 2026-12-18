import PEPSProofs.FrontierGraphCut
import PEPSProofs.ObservableReduction
import QICLean.Algebra.MatrixAux

/-! Gluing a fixed cluster to the exterior boundary state and reading out its
ordinary or projected norm. -/

namespace PEPSProofs.FrontierFive.Cut

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped Matrix BigOperators ComplexConjugate ComplexOrder

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev IsInside (c : Cut G) (e : Edge G) : Prop :=
  e.1.1 ∈ c.removed ∧ e.1.2 ∈ c.removed

abbrev InsideEdge (c : Cut G) := {e : Edge G // c.IsInside e}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem inside_of_not_outside_or_boundary (c : Cut G) (e : Edge G)
    (hOut : ¬ c.IsInternal e) (hBoundary : ¬ c.IsBoundary e) : c.IsInside e := by
  by_cases hl : e.1.1 ∈ c.removed <;> by_cases hr : e.1.2 ∈ c.removed
  · exact ⟨hl, hr⟩
  · exact (hBoundary (Or.inl ⟨hl, hr⟩)).elim
  · exact (hBoundary (Or.inr ⟨hl, hr⟩)).elim
  · exact (hOut ⟨hl, hr⟩).elim

omit [Fintype V] [DecidableRel G.Adj] in
private theorem boundary_of_removed_not_inside (c : Cut G) (v : c.removed)
    (e : IncidentEdge G v.1) (h : ¬ c.IsInside e.1) : c.IsBoundary e.1 := by
  have hv := v.2
  rcases e.2 with hl | hr
  · exact Or.inl ⟨hl.symm ▸ hv, fun hm => h ⟨hl.symm ▸ hv, hm⟩⟩
  · exact Or.inr ⟨fun hm => h ⟨hm, hr.symm ▸ hv⟩, hr.symm ▸ hv⟩

/-- The labels seen by a site inside the cut. -/
def cutAtRemoved (c : Cut G) (v : c.removed) (η : c.InsideEdge → Fin D)
    (b : c.BoundaryEdge → Fin D) : SiteIndex G D v.1 :=
  fun e => if h : c.IsInside e.1 then η ⟨e.1, h⟩
    else b ⟨e.1, c.boundary_of_removed_not_inside v e h⟩

private abbrev CutConfigs (c : Cut G) (D : ℕ) :=
  (c.InternalEdge → Fin D) × (c.BoundaryEdge → Fin D) × (c.InsideEdge → Fin D)

private def cutEdgePart (c : Cut G) (e : Edge G) :
    c.InternalEdge ⊕ c.BoundaryEdge ⊕ c.InsideEdge :=
  if ho : c.IsInternal e then .inl ⟨e, ho⟩
  else if hb : c.IsBoundary e then .inr (.inl ⟨e, hb⟩)
  else .inr (.inr ⟨e, c.inside_of_not_outside_or_boundary e ho hb⟩)

private def splitCutEdge (c : Cut G) :
    Edge G ≃ c.InternalEdge ⊕ c.BoundaryEdge ⊕ c.InsideEdge where
  toFun := c.cutEdgePart
  invFun e := e.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  left_inv e := by
    unfold cutEdgePart
    split
    · rfl
    · split <;> rfl
  right_inv e := by
    rcases e with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · change c.cutEdgePart e = _
      exact dite_eq_left he
    · have hOut : ¬ c.IsInternal e := fun ho => he.elim (fun h => ho.1 h.1) (fun h => ho.2 h.2)
      change c.cutEdgePart e = _
      exact (dite_eq_right hOut).trans (dite_eq_left he)
    · have hOut : ¬ c.IsInternal e := fun ho => ho.1 he.1
      have hBoundary : ¬ c.IsBoundary e := fun hb => hb.elim (fun h => h.2 he.2) (fun h => h.1 he.1)
      change c.cutEdgePart e = _
      exact (dite_eq_right hOut).trans (dite_eq_right hBoundary)

private def splitCutConfigs (c : Cut G) :
    (Edge G → Fin D) ≃ CutConfigs c D :=
  ((c.splitCutEdge).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitCutConfigs_symm_apply (c : Cut G) (q : CutConfigs c D) (e : Edge G) :
    (c.splitCutConfigs.symm q) e =
      if ho : c.IsInternal e then q.1 ⟨e, ho⟩
      else if hb : c.IsBoundary e then q.2.1 ⟨e, hb⟩
      else q.2.2 ⟨e, c.inside_of_not_outside_or_boundary e ho hb⟩ := by
  change (Sum.elim q.1 (Sum.elim q.2.1 q.2.2)) (c.cutEdgePart e) = _
  unfold cutEdgePart
  by_cases ho : c.IsInternal e
  · simp only [dite_eq_left ho, Sum.elim_inl]
  · by_cases hb : c.IsBoundary e
    · simp only [dite_eq_right ho, dite_eq_left hb, Sum.elim_inr, Sum.elim_inl]
    · simp only [dite_eq_right ho, dite_eq_right hb, Sum.elim_inr]

omit [Fintype V] in
private theorem atSite_splitCutConfigs_remaining (c : Cut G) (q : CutConfigs c D)
    (v : c.Remaining) :
    atSite v.1 (c.splitCutConfigs.symm q) = c.cutAtSite v q.1 q.2.1 := by
  funext e
  change (c.splitCutConfigs.symm q) e.1 = _
  rw [splitCutConfigs_symm_apply]
  unfold cutAtSite
  by_cases h : c.IsInternal e.1
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, dite_eq_left (c.boundary_of_not_internal v e h)]

omit [Fintype V] in
private theorem atSite_splitCutConfigs_removed (c : Cut G) (q : CutConfigs c D)
    (v : c.removed) :
    atSite v.1 (c.splitCutConfigs.symm q) = c.cutAtRemoved v q.2.2 q.2.1 := by
  funext e
  change (c.splitCutConfigs.symm q) e.1 = _
  rw [splitCutConfigs_symm_apply]
  unfold cutAtRemoved
  have ho : ¬ c.IsInternal e.1 := fun h => e.2.elim
    (fun hv => h.1 (hv.symm ▸ v.2)) (fun hv => h.2 (hv.symm ▸ v.2))
  by_cases hi : c.IsInside e.1
  · have hb : ¬ c.IsBoundary e.1 := fun h => h.elim (fun h => h.2 hi.2) (fun h => h.1 hi.1)
    simp [hi, ho, hb]
  · simp [hi, ho, c.boundary_of_removed_not_inside v e hi]

/-- Contract the interior site operators while leaving the shared boundary
indices free, taking the ket as the row index. -/
def interiorEffect (c : Cut G)
    (B : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  Matrix.of fun a b => ∑ ket : c.InsideEdge → Fin D, ∑ bra : c.InsideEdge → Fin D,
    ∏ v : c.removed, B v (c.cutAtRemoved v ket a) (c.cutAtRemoved v bra b)

/-- Use the given activities outside the cut and arbitrary operators inside. -/
def fillCut (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (B : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ) :
    SiteOperators G D :=
  fun v => if h : v ∈ c.removed then B ⟨v, h⟩ else activityOperators A U v

private theorem sum_cut_pair {O B I : Type*} [Fintype O] [Fintype B] [Fintype I]
    (f : O × B × I → O × B × I → ℂ) :
    (∑ ket, ∑ bra, f ket bra) =
      ∑ bb : B, ∑ bk : B, ∑ ok : O, ∑ ob : O, ∑ ik : I, ∑ ib : I,
        f (ok, bk, ik) (ob, bb, ib) := by
  let e : (B × B) × (O × O) × (I × I) ≃ (O × B × I) × (O × B × I) :=
    { toFun := fun z => ((z.2.1.1, z.1.2, z.2.2.1), (z.2.1.2, z.1.1, z.2.2.2))
      invFun := fun z => ((z.2.2.1, z.1.2.1), (z.1.1, z.2.1), (z.1.2.2, z.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← e.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

/-- Exact gluing across the exposed edges. The exterior Gram takes the bra as
its row, so the contraction is an ordinary matrix trace pairing. -/
theorem doubleContraction_fill_cut (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (B : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ) :
    doubleContraction (c.fillCut A U B) = (c.cutGram A U * c.interiorEffect B).trace := by
  classical
  let : Fintype c.InsideEdge := Subtype.fintype c.IsInside
  let : Fintype ((c.BoundaryEdge → Fin D) × (c.InsideEdge → Fin D)) := instFintypeProd _ _
  let : Fintype (CutConfigs c D) := instFintypeProd _ _
  let e := c.splitCutConfigs (D := D)
  have hsplit (k b : CutConfigs c D) :
      (∏ v, c.fillCut A U B v (atSite v (e.symm k)) (atSite v (e.symm b))) =
      (∏ v : c.Remaining, activityOperators A U v.1
        (c.cutAtSite v k.1 k.2.1) (c.cutAtSite v b.1 b.2.1)) *
      ∏ v : c.removed, B v (c.cutAtRemoved v k.2.2 k.2.1) (c.cutAtRemoved v b.2.2 b.2.1) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ c.removed), mul_comm]
    congr 1
    · refine Finset.prod_congr (by ext v; simp only [Finset.mem_univ]) fun v _ => ?_
      simp only [e, atSite_splitCutConfigs_remaining, fillCut, dite_eq_right v.2]
    · refine Finset.prod_congr (by ext v; simp only [Finset.mem_univ]) fun v _ => ?_
      simp only [e, atSite_splitCutConfigs_removed, fillCut, dite_eq_left v.2]
  unfold doubleContraction
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp, hsplit]
  rw [sum_cut_pair]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cutGram_apply,
    interiorEffect, Matrix.of_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Read the interior effect on the trace-normalized exterior state. -/
def normalizedCutReadout (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (B : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ) : ℝ :=
  (c.cutState A U * c.interiorEffect B).trace.re

private theorem cutGram_trace_real (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    ((c.cutGram A U).trace.re : ℂ) = (c.cutGram A U).trace := by
  have h := Complex.nonneg_iff.mp (c.cutGram_posSemidef A U).trace_nonneg
  exact Complex.ext (Complex.ofReal_re _) h.2

/-- The unnormalized exterior contributes only its trace to a normalized readout. -/
theorem doubleContraction_fill_cut_re (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (B : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ)
    (hT : (c.cutGram A U).trace ≠ 0) :
    (doubleContraction (c.fillCut A U B)).re =
      (c.cutGram A U).trace.re * c.normalizedCutReadout A U B := by
  rw [doubleContraction_fill_cut, normalizedCutReadout]
  have h : (c.cutGram A U * c.interiorEffect B).trace =
      (c.cutGram A U).trace * (c.cutState A U * c.interiorEffect B).trace := by
    rw [cutState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [h]
  conv_lhs => rw [← c.cutGram_trace_real A U]
  simp [Complex.mul_re]

/-- The exterior scalar cancels between any two interior readouts on the same cut. -/
theorem ratio_fill_cut (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (B₁ B₂ : (v : c.removed) → Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ)
    (hT : (c.cutGram A U).trace ≠ 0) :
    (doubleContraction (c.fillCut A U B₁)).re / (doubleContraction (c.fillCut A U B₂)).re =
      c.normalizedCutReadout A U B₁ / c.normalizedCutReadout A U B₂ := by
  rw [c.doubleContraction_fill_cut_re A U B₁ hT, c.doubleContraction_fill_cut_re A U B₂ hT]
  apply mul_div_mul_left
  intro hz
  exact hT (by rw [← c.cutGram_trace_real A U, hz, Complex.ofReal_zero])

variable [NeZero p]

/-- The retained physical row at a measured site is its contraction with the
prescribed vector. The other rows are zero. -/
def projectedSiteRows (c : Cut G) (A : SiteRows G D p) (φ : c.removed → Fin p → ℂ) :
    SiteRows G D p :=
  fun v => if hv : v ∈ c.removed then fun s i =>
    if s = 0 then ∑ a, star (φ ⟨v, hv⟩ a) * A v a i else 0
  else A v

omit [Fintype V] in
theorem projectedSiteRows_remaining (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (v : c.Remaining) :
    c.projectedSiteRows A φ v.1 = A v.1 := by
  simp only [projectedSiteRows, dite_eq_right v.2]

omit [Fintype V] in
theorem projectedSiteRows_removed (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (v : c.removed) (s : Fin p) (i : SiteIndex G D v.1) :
    c.projectedSiteRows A φ v.1 s i =
      if s = 0 then ∑ a, star (φ v a) * A v.1 a i else 0 := by
  simp only [projectedSiteRows, dite_eq_left v.2]

omit [Fintype V] in
/-- The projected Gram is exactly the single collapsed row's outer product,
using the same normalization as the unprojected network. -/
theorem projectedSiteGram_removed (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (v : c.removed) (a b : SiteIndex G D v.1) :
    activeGram (c.projectedSiteRows A φ) v.1 a b = (p : ℂ)⁻¹ *
      (∑ s, star (φ v s) * A v.1 s a) * star (∑ s, star (φ v s) * A v.1 s b) := by
  simp only [activeGram, Matrix.of_apply, projectedSiteRows_removed]
  rw [Finset.sum_eq_single 0]
  · simp [mul_assoc]
  · intro i _ hi
    simp [hi]
  · simp

omit [NeZero p] in
private theorem fillCut_activeGram (c : Cut G) (A B : SiteRows G D p)
    (hOutside : ∀ v : c.Remaining, B v.1 = A v.1) :
    c.fillCut A Finset.univ (fun v => activeGram B v.1) = activityOperators B Finset.univ := by
  funext v
  by_cases hv : v ∈ c.removed
  · simp [fillCut, hv, activityOperators]
  · simp [fillCut, hv, activityOperators, activeGram, hOutside ⟨v, hv⟩]

/-- The ratio of the full-network norms is exactly the ratio of the two
readouts on the same exterior state. -/
theorem graphSquaredNorm_ratio_fill_cut (c : Cut G) (A B : SiteRows G D p)
    (hOutside : ∀ v : c.Remaining, B v.1 = A v.1) (hD : D ≠ 0)
    (hT : (c.cutGram A Finset.univ).trace ≠ 0) :
    graphSquaredNorm B / graphSquaredNorm A =
      c.normalizedCutReadout A Finset.univ (fun v => activeGram B v.1) /
        c.normalizedCutReadout A Finset.univ (fun v => activeGram A v.1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [graphSquaredNorm_eq_partialContraction B (NeZero.ne p) hD,
    graphSquaredNorm_eq_partialContraction A (NeZero.ne p) hD,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hd)),
    partialContraction, partialContraction, div_div_div_cancel_right₀ (pow_ne_zero _ hd),
    ← c.fillCut_activeGram A B hOutside, ← c.fillCut_activeGram A A (fun _ => rfl)]
  exact c.ratio_fill_cut A Finset.univ _ _ hT

private def splitCutPhysical (c : Cut G) :
    (V → Fin p) ≃ (c.removed → Fin p) × (c.Remaining → Fin p) :=
  Equiv.piEquivPiSubtypeProd (fun v => v ∈ c.removed) (fun _ => Fin p)

/-- The original PEPS coefficients with the cluster and exterior physical
configurations written as two arguments. -/
def cutWavefunction (c : Cut G) (A : SiteRows G D p)
    (a : c.removed → Fin p) (y : c.Remaining → Fin p) : ℂ :=
  TNLean.PEPS.stateCoeff (siteRowsTensor A) (c.splitCutPhysical.symm (a, y))

omit [NeZero p] in
theorem observableStateNorm_cutWavefunction (c : Cut G) (A : SiteRows G D p) :
    observableStateNorm (c.cutWavefunction A) = graphSquaredNorm A := by
  classical
  let : Fintype ((c.removed → Fin p) × (c.Remaining → Fin p)) := instFintypeProd _ _
  unfold observableStateNorm graphSquaredNorm
  let f (a : c.removed → Fin p) (y : c.Remaining → Fin p) :=
    Complex.normSq (c.cutWavefunction A a y)
  calc
    _ = ∑ a, ∑ y, f a y := Finset.sum_comm
    _ = ∑ q : (c.removed → Fin p) × (c.Remaining → Fin p), f q.1 q.2 :=
      (Fintype.sum_prod_type' _).symm
    _ = _ := by
      simpa only [f, cutWavefunction] using
        c.splitCutPhysical.symm.sum_comp
          (fun σ : V → Fin p => Complex.normSq (TNLean.PEPS.stateCoeff (siteRowsTensor A) σ))

omit [NeZero p] in
private theorem cutWavefunction_expand (c : Cut G) (A : SiteRows G D p)
    (a : c.removed → Fin p) (y : c.Remaining → Fin p) :
    c.cutWavefunction A a y = ∑ η : Edge G → Fin D,
      (∏ v : c.removed, A v.1 (a v) (atSite v.1 η)) *
        ∏ v : c.Remaining, A v.1 (y v) (atSite v.1 η) := by
  classical
  change (∑ η : Edge G → Fin D, ∏ v, A v ((c.splitCutPhysical.symm (a, y)) v) (atSite v η)) = _
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ c.removed)]
  congr 1
  · refine Finset.prod_congr (by ext v; simp only [Finset.mem_univ]) fun v _ => ?_
    simp only [splitCutPhysical, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left v.2]
  · refine Finset.prod_congr (by ext v; simp only [Finset.mem_univ]) fun v _ => ?_
    simp only [splitCutPhysical, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right v.2]

private theorem cutWavefunction_projected_zero (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (y : c.Remaining → Fin p) :
    c.cutWavefunction (c.projectedSiteRows A φ) 0 y =
      ∑ a, star (productProjectorVector φ a) * c.cutWavefunction A a y := by
  classical
  simp only [cutWavefunction_expand, projectedSiteRows_removed, projectedSiteRows_remaining,
    Pi.zero_apply, ite_true]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp_rw [productProjectorVector, star_prod, ← mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.sum_mul]
  congr 1
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : c.removed => (Finset.univ : Finset (Fin p)))
      (fun v s => star (φ v s) * A v.1 s (atSite v.1 η)))

private theorem cutWavefunction_projected_other (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (y : c.Remaining → Fin p)
    {a : c.removed → Fin p} (ha : a ≠ 0) :
    c.cutWavefunction (c.projectedSiteRows A φ) a y = 0 := by
  classical
  have h : ∃ v, a v ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha (funext hn)
  obtain ⟨v, hv⟩ := h
  rw [cutWavefunction_expand]
  refine Finset.sum_eq_zero fun η _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  simp only [projectedSiteRows_removed, ite_eq_right hv]

/-- The single-row projection is the exact physical product-projector norm. -/
theorem graphSquaredNorm_projectedSiteRows (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) :
    graphSquaredNorm (c.projectedSiteRows A φ) = projectedStateNorm (c.cutWavefunction A) φ := by
  classical
  rw [← observableStateNorm_cutWavefunction c (c.projectedSiteRows A φ),
    observableStateNorm, projectedStateNorm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single 0]
  · rw [cutWavefunction_projected_zero]
  · intro a _ ha
    simp only [cutWavefunction_projected_other c A φ y ha, map_zero]
  · simp

/-- The fixed-cluster Born probability is a ratio of trace pairings with the
same normalized exterior state. -/
theorem graphBornRatio_eq_cutReadoutRatio (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (hD : D ≠ 0) (hT : (c.cutGram A Finset.univ).trace ≠ 0) :
    projectedStateNorm (c.cutWavefunction A) φ / observableStateNorm (c.cutWavefunction A) =
      c.normalizedCutReadout A Finset.univ (fun v => activeGram (c.projectedSiteRows A φ) v.1) /
        c.normalizedCutReadout A Finset.univ (fun v => activeGram A v.1) := by
  rw [← graphSquaredNorm_projectedSiteRows, observableStateNorm_cutWavefunction]
  exact c.graphSquaredNorm_ratio_fill_cut A _ (c.projectedSiteRows_remaining A φ) hD hT

/-- Contract the interior single-layer amplitudes and keep the boundary open. -/
def interiorAmplitude (c : Cut G) (A : SiteRows G D p) :
    Matrix ((v : c.removed) → Fin p ⊕ SiteIndex G D v.1) (c.BoundaryEdge → Fin D) ℂ :=
  Matrix.of fun σ b => ∑ η : c.InsideEdge → Fin D, ∏ v : c.removed,
    partialAmplitude A Finset.univ v.1 (σ v) (c.cutAtRemoved v η b)

omit [NeZero p] in
/-- The ket-first boundary effect is the transpose of the interior Gram. -/
theorem interiorEffect_activeGram_eq (c : Cut G) (A : SiteRows G D p) :
    c.interiorEffect (fun v => activeGram A v.1) =
      ((c.interiorAmplitude A)ᴴ * c.interiorAmplitude A)ᵀ := by
  classical
  ext a b
  let rows (v : c.removed) : Finset (Fin p ⊕ SiteIndex G D v.1) := Finset.univ
  let layer (z : c.BoundaryEdge → Fin D) (v : c.removed) (s : Fin p ⊕ SiteIndex G D v.1)
      (η : c.InsideEdge → Fin D) := partialAmplitude A Finset.univ v.1 s (c.cutAtRemoved v η z)
  calc
    _ = ∑ σ ∈ Fintype.piFinset rows,
        (∑ η, ∏ v, layer a v (σ v) η) * star (∑ η, ∏ v, layer b v (σ v) η) := by
      rw [finite_double_layer_pairing rows (layer a) (layer b)]
      simp only [interiorEffect, Matrix.of_apply]
      refine Finset.sum_congr rfl fun ket _ => Finset.sum_congr rfl fun bra _ =>
        Finset.prod_congr rfl fun v _ => ?_
      simpa only [layer, rows, Finset.mem_univ, activityOperators, ite_true, Complex.star_def] using
        (partialAmplitude_gram A Finset.univ v.1
          (c.cutAtRemoved v ket a) (c.cutAtRemoved v bra b)).symm
    _ = _ := by
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        interiorAmplitude, Matrix.of_apply, rows, Fintype.piFinset_univ, layer]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [NeZero p] in
theorem interiorEffect_activeGram_posSemidef (c : Cut G) (A : SiteRows G D p) :
    (c.interiorEffect (fun v => activeGram A v.1)).PosSemidef := by
  rw [interiorEffect_activeGram_eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).transpose

omit [NeZero p] in
theorem normalizedCutReadout_activeGram_nonneg (c : Cut G) (A B : SiteRows G D p) (U : Finset V) :
    0 ≤ c.normalizedCutReadout A U (fun v => activeGram B v.1) :=
  (Complex.nonneg_iff.mp ((c.cutState_posSemidef A U).trace_mul_nonneg
    (c.interiorEffect_activeGram_posSemidef B))).1

omit [Fintype V] [NeZero p] in
private theorem cutAtRemoved_all_eq_iff (c : Cut G)
    (k l : c.InsideEdge → Fin D) (a b : c.BoundaryEdge → Fin D) :
    (∀ v : c.removed, c.cutAtRemoved v k a = c.cutAtRemoved v l b) ↔ k = l ∧ a = b := by
  constructor
  · intro h
    constructor
    · funext e
      let v : c.removed := ⟨e.1.1.1, e.2.1⟩
      let i : IncidentEdge G v.1 := ⟨e.1, Or.inl rfl⟩
      simpa only [cutAtRemoved, i, v, dite_eq_left e.2] using congrFun (h v) i
    · funext e
      rcases e.2 with hl | hr
      · let v : c.removed := ⟨e.1.1.1, hl.1⟩
        let i : IncidentEdge G v.1 := ⟨e.1, Or.inl rfl⟩
        have hi : ¬ c.IsInside e.1 := fun he => hl.2 he.2
        simpa only [cutAtRemoved, i, v, dite_eq_right hi] using congrFun (h v) i
      · let v : c.removed := ⟨e.1.1.2, hr.2⟩
        let i : IncidentEdge G v.1 := ⟨e.1, Or.inr rfl⟩
        have hi : ¬ c.IsInside e.1 := fun he => hr.1 he.1
        simpa only [cutAtRemoved, i, v, dite_eq_right hi] using congrFun (h v) i
  · rintro ⟨rfl, rfl⟩ _
    rfl

omit [NeZero p] in
/-- Identity operators on the cluster give the identity boundary readout,
scaled by one free label for each bond internal to the cluster. -/
theorem interiorEffect_one (c : Cut G) :
    c.interiorEffect (D := D) (fun _ => 1) =
      ((D : ℂ) ^ Fintype.card c.InsideEdge) • 1 := by
  classical
  ext a b
  have hprod (k l : c.InsideEdge → Fin D) :
      (∏ v : c.removed, (1 : Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ)
        (c.cutAtRemoved v k a) (c.cutAtRemoved v l b)) =
      if k = l ∧ a = b then 1 else 0 := by
    simp only [Matrix.one_apply]
    by_cases h : k = l ∧ a = b
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h]
      have hx : ∃ v : c.removed, c.cutAtRemoved v k a ≠ c.cutAtRemoved v l b := by
        by_contra hn
        push Not at hn
        exact h ((c.cutAtRemoved_all_eq_iff k l a b).mp hn)
      obtain ⟨v, hv⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  simp only [interiorEffect, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hprod]
  rw [Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · simp [h]

omit [NeZero p] in
theorem normalizedCutReadout_one (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (hT : (c.cutGram A U).trace ≠ 0) :
    c.normalizedCutReadout A U (fun _ => 1) = (D : ℝ) ^ Fintype.card c.InsideEdge := by
  rw [normalizedCutReadout, interiorEffect_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, c.cutState_trace A U hT, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]

omit [NeZero p] in
/-- At each partially filled cluster the rescaled readout is the corresponding
partial contraction divided by the original exterior-only contraction. -/
theorem normalizedCutReadout_partialFill (c : Cut G) (A B : SiteRows G D p)
    (U S : Finset V) (hU : Disjoint U c.removed) (hS : S ⊆ c.removed)
    (hOutside : ∀ v : c.Remaining, B v.1 = A v.1) (hD : D ≠ 0)
    (hT : (c.cutGram A U).trace ≠ 0) :
    c.normalizedCutReadout A U (fun v => activityOperators B S v.1) /
        (D : ℝ) ^ Fintype.card c.InsideEdge =
      partialContraction B (U ∪ S) / partialContraction B U := by
  have hFill : c.fillCut A U (fun v => activityOperators B S v.1) = activityOperators B (U ∪ S) := by
    funext v
    by_cases hv : v ∈ c.removed
    · have hu : v ∉ U := fun hu => Finset.disjoint_left.mp hU hu hv
      simp [fillCut, hv, activityOperators, hu]
    · have hs : v ∉ S := fun hs => hv (hS hs)
      simp [fillCut, hv, activityOperators, hs, activeGram, hOutside ⟨v, hv⟩]
  have hZero : c.fillCut A U (fun _ => 1) = activityOperators B U := by
    funext v
    by_cases hv : v ∈ c.removed
    · have hu : v ∉ U := fun hu => Finset.disjoint_left.mp hU hu hv
      simp [fillCut, hv, activityOperators, hu]
    · simp [fillCut, hv, activityOperators, activeGram, hOutside ⟨v, hv⟩]
  have h := c.ratio_fill_cut A U (fun v => activityOperators B S v.1) (fun _ => 1) hT
  rw [hFill, hZero, c.normalizedCutReadout_one A U hT] at h
  unfold partialContraction
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hd)]
  exact h.symm

/-- One filling step is the ordinary one-hole cavity readout for the current
partially filled cluster. This allows conditioning at the fresh site. -/
theorem normalizedCutReadout_insert_ratio (c : Cut G) (A B : SiteRows G D p)
    (U S : Finset V) (hU : Disjoint U c.removed) (hS : S ⊆ c.removed)
    (hOutside : ∀ v : c.Remaining, B v.1 = A v.1) (hD : D ≠ 0)
    (hT : (c.cutGram A U).trace ≠ 0) (hF : partialContraction B U ≠ 0)
    {v : V} (hvX : v ∈ c.removed) (hvS : v ∉ S) :
    c.normalizedCutReadout A U (fun x => activityOperators B (insert v S) x.1) /
      c.normalizedCutReadout A U (fun x => activityOperators B S x.1) =
        (cavityState (activityOperators B (U ∪ S)) v * activeGram B v).trace.re := by
  have hvU : v ∉ U := fun hv => Finset.disjoint_left.mp hU hv hvX
  have hv : v ∉ U ∪ S := by simp [hvU, hvS]
  have hI : insert v S ⊆ c.removed := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hvX
    · exact hS hw
  have hd : (D : ℝ) ^ Fintype.card c.InsideEdge ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hD)
  rw [← div_div_div_cancel_right₀ hd,
    c.normalizedCutReadout_partialFill A B U (insert v S) hU hI hOutside hD hT,
    c.normalizedCutReadout_partialFill A B U S hU hS hOutside hD hT,
    div_div_div_cancel_right₀ hF,
    show U ∪ insert v S = insert v (U ∪ S) by ext w; simp]
  exact activity_readout_eq_cavityTrace B (U ∪ S) v hv hD

end

end PEPSProofs.FrontierFive.Cut

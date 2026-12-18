import PEPSProofs.FrontierActualReadout
import PEPSProofs.FrontierReadout
import PEPSProofs.FrontierSectors

/-! From sector moments to trace distance on an arbitrary finite exterior boundary. -/

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

open FrontierSectors

noncomputable section

/-- Number a full bond-five boundary with the given order of its legs. -/
def exteriorIndex (n : ℕ) : Unit × Register n ≃ Fin (5 ^ n) :=
  Fintype.equivOfCardEq (by simp [register_card])

def exteriorMatrix (n : ℕ) (A : Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) :
    Matrix (Unit × Register n) (Unit × Register n) ℂ :=
  A.submatrix (exteriorIndex n) (exteriorIndex n)

private theorem omittedCount_cons {n : ℕ} (b : Bool) (c : Fin n → Bool) :
    omittedCount (Fin.cons b c) = (if b then 0 else 1) + omittedCount c := by
  have count {m : ℕ} (f : Fin m → Bool) :
      omittedCount f = ∑ i, (if f i = false then 1 else 0 : ℕ) := by
    simp [omittedCount]
  rw [count (Fin.cons b c), Fin.sum_univ_succ, count c]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp

/-- Summing the factors from the omitted legs gives the full binomial weight. -/
theorem sum_boundary_omission_weights (n : ℕ) :
    (∑ choose : Fin n → Bool, (1 / 5 : ℝ) ^ omittedCount choose) = (6 / 5 : ℝ) ^ n := by
  induction n with
  | zero => simp [omittedCount]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
      (fun choose => (1 / 5 : ℝ) ^ omittedCount choose), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, omittedCount_cons, Bool.false_eq_true, ite_false, ite_true, zero_add, pow_add,
      pow_one, ← Finset.mul_sum, ih]
    ring

/-- If every projected sector on an `n`-leg exterior has the same squared
moment bound, the mean trace distance has prefactor `2 sqrt(6^n)`. -/
theorem mean_trace_exterior_of_sector_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (Δ : Ω → Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) (hΔ : AEStronglyMeasurable Δ μ) (t : ℕ)
    (hInt : ∀ choose : Fin n → Bool,
      Integrable (fun x => projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose) μ)
    (hBound : ∀ choose : Fin n → Bool,
      (∫ x, projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose ∂μ) ≤ 4 * Cut.squaredRate ^ t) :
    (∫ x, Matrix.traceNorm (Δ x) ∂μ) ≤
      2 * Real.sqrt ((6 : ℝ) ^ n) * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) := by
  let a := fun choose : Fin n → Bool => (1 / 5 : ℝ) ^ omittedCount choose
  let err := fun (choose : Fin n → Bool) x => projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose
  have hSum (x : Ω) : (∑ choose, a choose * err choose x) = ‖Δ x‖ ^ 2 := by
    simpa only [a, err, sectorSquared_eq_projMarginal, exteriorMatrix, Matrix.frobenius_norm_submatrix_equiv] using
      sum_sectorSquared_eq n (exteriorMatrix n (Δ x))
  have hWeighted (choose : Fin n → Bool) : Integrable (fun x => a choose * err choose x) μ :=
    (hInt choose).const_mul _
  have hSecond : Integrable (fun x => ‖Δ x‖ ^ 2) μ :=
    (integrable_finsetSum _ fun choose _ => hWeighted choose).congr (ae_of_all _ hSum)
  have hSq : (∫ x, ‖Δ x‖ ^ 2 ∂μ) ≤ ((6 / 5 : ℝ) ^ n) * (4 * Cut.squaredRate ^ t) := by
    rw [integral_congr_ae (ae_of_all _ fun x => (hSum x).symm), integral_finsetSum _ fun choose _ => hWeighted choose]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ choose, a choose * (4 * Cut.squaredRate ^ t) := Finset.sum_le_sum fun choose _ =>
        mul_le_mul_of_nonneg_left (hBound choose) (by dsimp [a]; positivity)
      _ = _ := by rw [← Finset.sum_mul, show ∑ choose, a choose = _ from sum_boundary_omission_weights n]
  have hRate : 0 ≤ Cut.squaredRate := by norm_num [Cut.squaredRate]
  calc
    _ ≤ Real.sqrt ((5 ^ n : ℕ) : ℝ) * Real.sqrt (∫ x, ‖Δ x‖ ^ 2 ∂μ) :=
      (integral_traceNorm_le_sqrt_second_moment μ Δ hΔ hSecond).2
    _ ≤ Real.sqrt ((5 ^ n : ℕ) : ℝ) * Real.sqrt (((6 / 5 : ℝ) ^ n) * (4 * Cut.squaredRate ^ t)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (by positivity : 0 ≤ (6 / 5 : ℝ) ^ n),
        Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), ← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ (5 : ℝ) ^ n),
        ← mul_pow, show (5 : ℝ) * (6 / 5) = 6 by norm_num, show Real.sqrt (4 : ℝ) = 2 by norm_num,
        Real.sqrt_eq_rpow (Cut.squaredRate ^ t), ← Real.rpow_natCast_mul hRate]
      unfold Cut.squaredRate
      simp only [div_eq_mul_inv]
      ac_rfl

/-- A support of at most `m` observed sites has at most `4m` boundary legs.
The resulting constant does not depend on the total graph size. -/
theorem exterior_trace_decay_factor_le {n m t : ℕ} (hn : n ≤ 4 * m) :
    2 * Real.sqrt ((6 : ℝ) ^ n) * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) ≤
      2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100) := by
  have hd : Real.sqrt ((6 : ℝ) ^ n) ≤ (6 : ℝ) ^ (2 * m) := by
    calc
      _ ≤ Real.sqrt ((6 : ℝ) ^ (4 * m)) := Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hn)
      _ = _ := by
        rw [show 4 * m = (2 * m) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  have hLog : Real.log (49 / 50 : ℝ) ≤ -1 / 50 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 50)
    linarith only [h]
  have hr : (49 / 50 : ℝ) ^ ((t : ℝ) / 2) ≤ Real.exp (-(t : ℝ) / 100) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (-1 / 50 : ℝ) * ((t : ℝ) / 2) := mul_le_mul_of_nonneg_right hLog (by positivity)
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hr (by positivity) (by positivity)

section Cuts

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Keep exactly the ordered cut pairs marked by a Boolean mask. -/
def Cut.maskSelection (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    Finset (V × V) :=
  (Finset.univ.filter fun i => choose i = true).map
    (order.toEmbedding.trans (Function.Embedding.subtype fun e => e ∈ c.selected))

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem Cut.maskSelection_subset (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    c.maskSelection order choose ⊆ c.selected := by
  intro e he
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
  exact (order j).property

abbrev Cut.maskCut (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) : Cut G :=
  c.restrict (c.maskSelection order choose) (c.maskSelection_subset order choose)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem Cut.maskCut_far (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool)
    (w : V) (t : ℕ) (h : c.Far w t) : (c.maskCut order choose).Far w t := by
  intro e he
  exact h e (c.maskSelection_subset order choose he)

private theorem weight_le_one (s c : ℕ) : weight s c ≤ 1 := by
  unfold weight
  split <;> norm_num

theorem Cut.frontierWeight_le_one (c : Cut G) : c.frontierWeight ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (Cut.weight_pos _ _).le) (fun _ _ => weight_le_one _ _)

/-- An arbitrary cut whose observed exterior is far from the changed site.
The compatibility premise identifies its actual mask errors with the
projected moments of the supplied exterior matrix. -/
theorem mean_trace_exterior_from_local_sector_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hdegree : ∀ u, G.degree u = 4)
    (w : V) (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (error : Cut G → ℝ)
    (hlocal : Cut.LocalSectorBounds w error) (t : ℕ) (hfar : c.Far w t)
    (Δ : Ω → Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (hInt : ∀ choose : Fin n → Bool,
      Integrable (fun x => projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose) μ)
    (hcompat : ∀ choose : Fin n → Bool,
      (∫ x, projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose ∂μ) =
        error (c.maskCut order choose)) :
    (∫ x, Matrix.traceNorm (Δ x) ∂μ) ≤
      2 * Real.sqrt ((6 : ℝ) ^ n) * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) := by
  apply mean_trace_exterior_of_sector_bounds μ Δ hΔ t hInt
  intro choose
  rw [hcompat]
  apply (Cut.projected_frontier_decay hdegree w error hlocal t (c.maskCut order choose)
    (c.maskCut_far order choose w t hfar)).trans
  have hw : ((c.maskCut order choose).frontierWeight : ℝ) ≤ 1 := by
    exact_mod_cast (c.maskCut order choose).frontierWeight_le_one
  have hRate : 0 ≤ Cut.squaredRate ^ t := by exact pow_nonneg (by norm_num [Cut.squaredRate]) _
  exact mul_le_mul_of_nonneg_right (by linarith) hRate

/-- Remove the observed support and initially retain every boundary leg on
the exterior side. -/
def exteriorCut (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Cut G where
  removed := X
  selected := Finset.univ.filter fun e : V × V => G.Adj e.1 e.2 ∧ e.1 ∉ X ∧ e.2 ∈ X
  valid _ he := (Finset.mem_filter.mp he).2

private def exteriorBoundaryEmbedding (X : Finset V) :
    (exteriorCut G X).selected ↪ Σ v : X, ↥(G.neighborFinset (v : V)) where
  toFun e :=
    let h := (exteriorCut G X).valid e.val e.property
    ⟨⟨e.val.2, h.2.2⟩, ⟨e.val.1, (G.mem_neighborFinset _ _).mpr h.1.symm⟩⟩
  inj' a b hab := by
    apply Subtype.ext
    exact congrArg (fun q : Σ v : X, ↥(G.neighborFinset (v : V)) => (q.2.val, q.1.val)) hab

/-- Graph degree bounds the number of exterior bonds by `4 * |X|`, even if
many of those bonds meet the same exterior site. -/
theorem exteriorCut_card_le (hdegree : ∀ v, G.degree v = 4) (X : Finset V) :
    (exteriorCut G X).selected.card ≤ 4 * X.card := by
  calc
    _ = Fintype.card (exteriorCut G X).selected := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Σ v : X, ↥(G.neighborFinset (v : V))) :=
      Fintype.card_le_of_embedding (exteriorBoundaryEmbedding X)
    _ = _ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hdegree, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      simp [Nat.mul_comm]

theorem exteriorCut_far (X : Finset V) (w : V) (t : ℕ)
    (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x) : (exteriorCut G X).Far w t := by
  intro e he
  have h := (exteriorCut G X).valid e he
  have hdist := h.1.reachable.dist_triangle_right w
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.1] at hdist
  exact (by
    have hx := hfar e.2 h.2.2
    omega)

/-- The uniform fixed-support bound with the explicit exponential decay
rate and a prefactor depending only on the maximum support size. -/
theorem mean_trace_fixed_exterior_from_local_sector_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hdegree : ∀ u, G.degree u = 4)
    (w : V) (X : Finset V) {m n : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (error : Cut G → ℝ) (hlocal : Cut.LocalSectorBounds w error) (t : ℕ)
    (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (Δ : Ω → Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (hInt : ∀ choose : Fin n → Bool,
      Integrable (fun x => projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose) μ)
    (hcompat : ∀ choose : Fin n → Bool,
      (∫ x, projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose ∂μ) =
        error ((exteriorCut G X).maskCut order choose)) :
    (∫ x, Matrix.traceNorm (Δ x) ∂μ) ≤
      2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100) := by
  have hn : n = (exteriorCut G X).selected.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr order
  have hn' : n ≤ 4 * m := hn.le.trans ((exteriorCut_card_le hdegree X).trans (Nat.mul_le_mul_left _ hm))
  exact (mean_trace_exterior_from_local_sector_bounds μ hdegree w (exteriorCut G X) order error hlocal t
    (exteriorCut_far X w t hfar) Δ hΔ hInt hcompat).trans (exterior_trace_decay_factor_le hn')

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem Cut.maskSelection_mem_iff (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected)
    (choose : Fin n → Bool) (i : Fin n) : (order i).val ∈ c.maskSelection order choose ↔ choose i = true := by
  simp only [Cut.maskSelection, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨j, h, hj⟩
    have he : j = i := order.injective (Subtype.ext hj)
    simpa [he] using h
  · exact fun h => ⟨i, h, rfl⟩

/-- The selected half-edge order associated with the order of oriented cut
pairs used by the induction. -/
def Cut.selectedOrder (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) : Fin n ≃ c.SelectedEdge :=
  order.trans c.selectedEdgeEquiv

omit [Fintype V] [DecidableRel G.Adj] in
/-- Chosen coordinate positions in the oriented order retain exactly their
corresponding exposed half-edge in the masked cut. -/
theorem Cut.maskCut_isSelected (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool)
    (i : Fin n) : (c.maskCut order choose).IsSelected (c.selectedOrder order i).val ↔ choose i = true := by
  let e := c.selectedOrder order i
  let S := c.maskSelection order choose
  let a := e.val.val.val.1
  let b := e.val.val.val.2
  change ((a,b) ∈ S ∨ (b,a) ∈ S) ↔ _
  have hMask := c.maskSelection_mem_iff order choose i
  have he : c.selectedEdgeEquiv.symm e = order i := c.selectedEdgeEquiv.symm_apply_apply _
  have hPair : (c.selectedEdgeEquiv.symm e).val =
      if (a,b) ∈ c.selected then (a,b) else (b,a) := by
    by_cases h : (a,b) ∈ c.selected
    · change (if hh : (a,b) ∈ c.selected then (⟨(a,b), hh⟩ : c.selected) else ⟨(b,a), _⟩).val = _
      simp [h]
    · change (if hh : (a,b) ∈ c.selected then (⟨(a,b), hh⟩ : c.selected) else ⟨(b,a), _⟩).val = _
      simp [h]
  rw [he] at hPair
  have hsub : S ⊆ c.selected := c.maskSelection_subset order choose
  by_cases h : (a,b) ∈ c.selected
  · have hRev : (b,a) ∉ c.selected := fun hh => (c.valid _ h).2.1 (c.valid _ hh).2.2
    have hRevS : (b,a) ∉ S := fun hh => hRev (hsub hh)
    rw [ite_eq_left h] at hPair
    rw [hPair] at hMask
    simpa only [hRevS, or_false] using hMask
  · have hNo : (a,b) ∉ S := fun hh => h (hsub hh)
    rw [ite_eq_right h] at hPair
    rw [hPair] at hMask
    simpa only [hNo, false_or] using hMask

private abbrev KeptBoundary {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // choose i = true}
private abbrev TracedBoundary {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // ¬ choose i = true}

private def boundaryMaskIndex {n : ℕ} (choose : Fin n → Bool) :
    (KeptBoundary choose → Fin 5) × (TracedBoundary choose → Fin 5) ≃ (Fin n → Fin 5) :=
  (Equiv.piEquivPiSubtypeProd (fun i => choose i = true) (fun _ => Fin 5)).symm

private def boundaryMaskRegister {n : ℕ} (choose : Fin n → Bool) :
    (KeptBoundary choose → Fin 5) × (TracedBoundary choose → Fin 5) ≃ Register n :=
  (boundaryMaskIndex choose).trans (FrontierFiveParseval.registerLabels n).symm

/-- A numbered basis of the selected exterior, respecting the original
order of its half-edges. -/
def Cut.numberedBoundaryIndex (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) :
    Fin (5 ^ n) ≃ (c.SelectedEdge → Fin 5) :=
  (exteriorIndex n).symm.trans <| (Equiv.uniqueProd (Register n) Unit).trans <|
    (FrontierFiveParseval.registerLabels n).trans ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin 5)))

/-- The actual selected boundary state with a fixed exterior numbering. -/
def Cut.numberedBoundaryState {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (A : SiteRows G 5 p) (U : Finset V) : Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ :=
  (c.selectedState A U).submatrix (c.numberedBoundaryIndex order) (c.numberedBoundaryIndex order)

private def Cut.maskKeptEquiv (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    KeptBoundary choose ≃ (c.maskCut order choose).SelectedEdge :=
  ((c.selectedOrder order).subtypeEquiv (fun i => (c.maskCut_isSelected order choose i).symm)).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun {_} h =>
      h.elim (fun h => Or.inl (c.maskSelection_subset order choose h))
        (fun h => Or.inr (c.maskSelection_subset order choose h))))

private def Cut.maskTracedEquiv (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    TracedBoundary choose ≃ c.NewlyTraced (c.maskSelection order choose) :=
  (c.selectedOrder order).subtypeEquiv (fun i => not_congr (c.maskCut_isSelected order choose i).symm)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem Cut.mask_split_labels (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool)
    (b : KeptBoundary choose → Fin 5) (t : TracedBoundary choose → Fin 5) :
    let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin 5))
    let d := (c.maskTracedEquiv order choose).arrowCongr (Equiv.refl (Fin 5))
    (c.splitSelected (c.maskSelection order choose) (c.maskSelection_subset order choose)).symm (s b, d t) =
      ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin 5))) (boundaryMaskIndex choose (b, t)) := by
  intro s d
  funext e
  obtain ⟨i, rfl⟩ := (c.selectedOrder order).surjective e
  have hOrder : ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin 5))
      (boundaryMaskIndex choose (b,t))) (c.selectedOrder order i) = boundaryMaskIndex choose (b,t) i := by
    change boundaryMaskIndex choose (b,t) ((c.selectedOrder order).symm (c.selectedOrder order i)) = _
    rw [Equiv.symm_apply_apply]
  rw [hOrder]
  let S := c.maskSelection order choose
  let hS := c.maskSelection_subset order choose
  let c' := c.maskCut order choose
  let nested := Equiv.piEquivPiSubtypeProd (fun e : c.SelectedEdge => c'.IsSelected e.val) (fun _ => Fin 5)
  let eKept : {e : c.SelectedEdge // c'.IsSelected e.val} ≃ c'.SelectedEdge :=
    Equiv.subtypeSubtypeEquivSubtype (fun {_} h =>
      h.elim (fun h => Or.inl (hS h)) (fun h => Or.inr (hS h)))
  change (nested.trans (Equiv.prodCongr (eKept.arrowCongr (Equiv.refl (Fin 5))) (Equiv.refl _))).symm
      (s b, d t) (c.selectedOrder order i) = _
  rw [Equiv.symm_trans_apply]
  by_cases hi : choose i = true
  · have hs : c'.IsSelected (c.selectedOrder order i).val := (c.maskCut_isSelected order choose i).mpr hi
    simp only [nested, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dite_eq_left hs]
    have hLabel : boundaryMaskIndex choose (b,t) i = b ⟨i,hi⟩ := by
      simp only [boundaryMaskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi]
    rw [hLabel]
    change b ((c.maskKeptEquiv order choose).symm (c.maskKeptEquiv order choose ⟨i,hi⟩)) = b ⟨i,hi⟩
    rw [Equiv.symm_apply_apply]
  · have hs : ¬ c'.IsSelected (c.selectedOrder order i).val := fun h => hi ((c.maskCut_isSelected order choose i).mp h)
    simp only [nested, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dite_eq_right hs]
    have hLabel : boundaryMaskIndex choose (b,t) i = t ⟨i,hi⟩ := by
      simp only [boundaryMaskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hi]
    rw [hLabel]
    change t ((c.maskTracedEquiv order choose).symm (c.maskTracedEquiv order choose ⟨i,hi⟩)) = t ⟨i,hi⟩
    rw [Equiv.symm_apply_apply]

private theorem partialTrace_reindex_of_index_eq {L P S P' S' : Type*} [Fintype S] [Fintype S']
    (A : Matrix L L ℂ) (q : P × S → L) (s : P' → P) (d : S' ≃ S)
    (u : P' × S' → L) (h : ∀ i j, q (s i, d j) = u (i, j)) :
    (Matrix.partialTraceRight (A.submatrix q q)).submatrix s s = Matrix.partialTraceRight (A.submatrix u u) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply]
  rw [← d.sum_comp]
  exact Fintype.sum_congr _ _ fun k => by rw [h, h]

set_option maxHeartbeats 900000 in
/-- After any exterior mask, the actual cut state is exactly the marginal
of the numbered exterior state, including the separately traced edges. -/
theorem Cut.mask_selectedState_numberedBoundary {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (choose : Fin n → Bool) (A : SiteRows G 5 p) (U : Finset V) :
    let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin 5))
    let e := fun t => ((), boundaryMaskRegister choose t)
    let X := exteriorMatrix n (c.numberedBoundaryState order A U)
    ((c.maskCut order choose).selectedState A U).submatrix s s = Matrix.partialTraceRight (X.submatrix e e) := by
  intro s e X
  let d := (c.maskTracedEquiv order choose).arrowCongr (Equiv.refl (Fin 5))
  let S := c.maskSelection order choose
  let q := c.splitSelected (D := 5) S (c.maskSelection_subset order choose)
  let M := (c.selectedState A U).submatrix q.symm q.symm
  let u := (c.numberedBoundaryIndex order) ∘ (exteriorIndex n) ∘ e
  have hIndex (b : KeptBoundary choose → Fin 5) (t : TracedBoundary choose → Fin 5) :
      q.symm (s b, d t) = c.numberedBoundaryIndex order (exteriorIndex n (e (b,t))) := by
    rw [show q.symm (s b, d t) = _ from c.mask_split_labels order choose b t]
    simp only [Cut.numberedBoundaryIndex, Equiv.trans_apply, Equiv.symm_apply_apply, e, boundaryMaskRegister,
      Equiv.uniqueProd_apply, Equiv.apply_symm_apply]
  have hReindex : (Matrix.partialTraceRight M).submatrix s s =
      Matrix.partialTraceRight ((c.selectedState A U).submatrix u u) :=
    partialTrace_reindex_of_index_eq _ q.symm s d u hIndex
  calc
    _ = (Matrix.partialTraceRight M).submatrix s s := by
      exact congrArg (fun Z : Matrix ((c.maskCut order choose).SelectedEdge → Fin 5)
        ((c.maskCut order choose).SelectedEdge → Fin 5) ℂ => Z.submatrix s s)
        (c.selectedState_restrict S (c.maskSelection_subset order choose) A U)
    _ = _ := hReindex

private theorem exterior_partialTrace_sub {α β : Type*} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceRight (A - B) = Matrix.partialTraceRight A - Matrix.partialTraceRight B :=
  (Matrix.partialTraceRightLM (α := α) (β := β)).map_sub A B

set_option maxHeartbeats 800000 in
/-- The observed error of the masked actual cut is the corresponding sector
of the original numbered exterior state difference. -/
theorem Cut.mask_observedErrorAt_eq_sector {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (choose : Fin n → Bool) (A : SiteRows G 5 p) (U U' : Finset V) :
    (c.maskCut order choose).observedErrorAt A U U' =
      projectedMarginalSquared n Unit
        (exteriorMatrix n (c.numberedBoundaryState order A U' - c.numberedBoundaryState order A U)) choose := by
  classical
  let c' := c.maskCut order choose
  let jEquiv := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl FrontierFiveBasis.Direction)
  let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin 5))
  let e := fun t => ((), boundaryMaskRegister choose t)
  let Z := c'.selectedState A U' - c'.selectedState A U
  let R := fun W => exteriorMatrix n (c.numberedBoundaryState order A W)
  change c'.observedErrorAt A U U' = projectedMarginalSquared n Unit (R U' - R U) choose
  rw [sector_eq_marginal_product_coordinates]
  change c'.observedErrorAt A U U' = ∑ l : KeptBoundary choose → FrontierFiveBasis.Direction,
    ‖(Matrix.partialTraceRight ((R U' - R U).submatrix e e) * indexedObservable l).trace‖ ^ 2
  have hM (W : Finset V) : Matrix.partialTraceRight ((R W).submatrix e e) = (c'.selectedState A W).submatrix s s :=
    (c.mask_selectedState_numberedBoundary order choose A W).symm
  have hX : Matrix.partialTraceRight ((R U' - R U).submatrix e e) = Z.submatrix s s := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply, exterior_partialTrace_sub, hM, Z]
  rw [hX, Cut.observedErrorAt, ← jEquiv.sum_comp]
  refine Fintype.sum_congr _ _ fun l => ?_
  change ‖(Z * indexedObservable (jEquiv l)).trace‖ ^ 2 =
    ‖(Z.submatrix s s * indexedObservable l).trace‖ ^ 2
  have hObs : (indexedObservable (jEquiv l)).submatrix s s = indexedObservable l := by
    ext r t
    simp only [Matrix.submatrix_apply, indexedObservable]
    exact Fintype.prod_equiv (c.maskKeptEquiv order choose).symm _ _ fun j => rfl
  rw [← hObs, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

/-- Decay for the actual exterior boundary of a fixed support. The
compatibility of all masks follows from the literal selected cut states. -/
theorem mean_trace_fixed_exterior_actual {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hdegree : ∀ u, G.degree u = 4)
    (w : V) (X : Finset V) {m n : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (samples : Ω → SiteRows G 5 p) (U U' : Finset V) (t : ℕ) (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (hΔ : AEStronglyMeasurable (fun x => (exteriorCut G X).numberedBoundaryState order (samples x) U' -
      (exteriorCut G X).numberedBoundaryState order (samples x) U) μ)
    (hInt : ∀ d : Cut G, Integrable (fun x => d.observedErrorAt (samples x) U U') μ)
    (hlocal : Cut.LocalSectorBounds w (fun d : Cut G => ∫ x, d.observedErrorAt (samples x) U U' ∂μ)) :
    (∫ x, Matrix.traceNorm ((exteriorCut G X).numberedBoundaryState order (samples x) U' -
      (exteriorCut G X).numberedBoundaryState order (samples x) U) ∂μ) ≤
      2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100) := by
  let c := exteriorCut G X
  let Δ := fun x => c.numberedBoundaryState order (samples x) U' - c.numberedBoundaryState order (samples x) U
  have hEq (choose : Fin n → Bool) (x : Ω) :
      (c.maskCut order choose).observedErrorAt (samples x) U U' =
        projectedMarginalSquared n Unit (exteriorMatrix n (Δ x)) choose :=
    c.mask_observedErrorAt_eq_sector order choose (samples x) U U'
  exact mean_trace_fixed_exterior_from_local_sector_bounds μ hdegree w X hm order _ hlocal t hfar Δ hΔ
    (fun choose => (hInt (c.maskCut order choose)).congr (ae_of_all μ (hEq choose)))
    (fun choose => integral_congr_ae (ae_of_all μ fun x => (hEq choose x).symm))

end Cuts

end

end PEPSProofs.FrontierFive

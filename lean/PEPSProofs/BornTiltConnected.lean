import PEPSProofs.ReadoutExteriorResummation

/-! Connecting supports of the actual partial-contraction cross-ratio.
The identity applies to arbitrary site rows, including rows pinned to a
physical outcome. -/

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexConjugate

namespace PEPSProofs.ReadoutBorn

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Connected supports contained in the retained set and the two holes. -/
def crossRatioSupports (G : SimpleGraph V) (U : Finset V) (v w : V) : Finset (Finset V) :=
  (exteriorRootComponents G (Finset.univ.erase w) v).filter
    (fun S ↦ S ⊆ insert v (insert w U))

omit [DecidableRel G.Adj] in
theorem mem_crossRatioSupports (U : Finset V) (v w : V) (S : Finset V) :
    S ∈ crossRatioSupports G U v w ↔ v ∈ S ∧ w ∈ S ∧
      replicaRootComponent G (S.erase v) v = S ∧ S ⊆ insert v (insert w U) := by
  rw [crossRatioSupports, Finset.mem_filter, mem_exteriorRootComponents]
  have h : (¬S ⊆ Finset.univ.erase w) ↔ w ∈ S := by
    simp only [Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true, not_forall, not_not]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩
  rw [h]
  tauto

/-- The activity of a single support in the oriented determinant expansion. -/
def crossRatioRootActivity (A : SiteRows G D p) (U S : Finset V) (v w : V) : ℝ :=
  (normalizedReplicaContraction (replicaActivity (activityOperators A (insert w U))
    (Finset.univ.erase w) (S.erase v) v (activeGram A v))).re

/-- The manuscript's activity with an antisymmetric insertion at each hole. -/
def crossRatioTwoHoleActivity (A : SiteRows G D p) (U S : Finset V) (v w : V) : ℝ :=
  let M := replicaActivity (activityOperators A (insert w U)) (Finset.univ.erase w)
    (S.erase v) v (activeGram A v)
  (normalizedReplicaContraction (Function.update M w
    (replicaTensor (activeGram A w) 1 - replicaTensor 1 (activeGram A w)))).re

private theorem replicaTensor_apply_swap {I : Type*} (X Y : Matrix I I ℂ) (i j : I × I) :
    replicaTensor X Y i.swap j.swap = replicaTensor Y X i j := by
  simp [replicaTensor, mul_comm]

private theorem replicaIdentity_apply_swap {I : Type*} [DecidableEq I] (i j : I × I) :
    (1 : Matrix (I × I) (I × I) ℂ) i.swap j.swap =
      (1 : Matrix (I × I) (I × I) ℂ) i j := by
  rw [← replicaTensor_one, replicaTensor_apply_swap]

/-- Swapping replicas identifies the one-sided activity with half of the
two-hole antisymmetrized term used in `fd:prop:identity`. -/
theorem crossRatioTwoHoleActivity_eq_two_mul (A : SiteRows G D p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S) :
    crossRatioTwoHoleActivity A U S v w = 2 * crossRatioRootActivity A U S v w := by
  let N := activityOperators A (insert w U)
  let B := (Finset.univ : Finset V).erase w
  let M := replicaActivity N B (S.erase v) v (activeGram A v)
  let X := replicaTensor (activeGram A w) 1
  let Y := replicaTensor 1 (activeGram A w)
  let R := Function.update M w (Y - 1)
  let e := Equiv.piCongrRight (fun _ : Edge G ↦ Equiv.prodComm (Fin D) (Fin D))
  have he (x : ReplicaLabels G D) (u : V) :
      replicaAtSite u (e x) = (replicaAtSite u x).swap := rfl
  have hMw : M w = X - 1 := by
    simp [M, replicaActivity, Finset.mem_erase, hvw.symm, hw,
      B, X, N, activityOperators]
  have hNv : N v = 1 := by simp [N, activityOperators, hv, hvw]
  have hentry (x y : ReplicaLabels G D) (u : V) :
      R u (replicaAtSite u (e x)) (replicaAtSite u (e y)) =
        if u = v then - M u (replicaAtSite u x) (replicaAtSite u y)
        else M u (replicaAtSite u x) (replicaAtSite u y) := by
    rw [he, he]
    by_cases huv : u = v
    · subst u
      rw [ite_eq_left (rfl : v = v)]
      simp only [R, Function.update_of_ne hvw, M, replicaActivity, Function.update_self,
        hNv, Matrix.sub_apply, replicaTensor_apply_swap, neg_sub]
    · rw [ite_eq_right huv]
      by_cases huw : u = w
      · subst u
        rw [hMw]
        simp only [R, Function.update_self, Matrix.sub_apply, X, Y, replicaTensor_apply_swap,
          replicaIdentity_apply_swap]
      · by_cases huS : u ∈ S.erase v
        · have huB : u ∈ B := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩
          simp only [R, Function.update_of_ne huw, M, replicaActivity, Function.update_of_ne huv,
            huS, huB, ite_true, Matrix.sub_apply, replicaTensor_apply_swap, replicaIdentity_apply_swap]
        · simp only [R, Function.update_of_ne huw, M, replicaActivity, Function.update_of_ne huv,
            huS, ite_false, replicaIdentity_apply_swap]
  have hprod (x y : ReplicaLabels G D) :
      (∏ u, R u (replicaAtSite u (e x)) (replicaAtSite u (e y))) =
        -(∏ u, M u (replicaAtSite u x) (replicaAtSite u y)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    rw [hentry x y v, ite_eq_left rfl, mul_neg]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [hentry, ite_eq_right (Finset.ne_of_mem_erase hu)]
  have hswap : replicaContraction R = - replicaContraction M := by
    change (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D,
      ∏ u, R u (replicaAtSite u x) (replicaAtSite u y)) = _
    rw [← e.sum_comp (fun x ↦ ∑ y : ReplicaLabels G D,
      ∏ u, R u (replicaAtSite u x) (replicaAtSite u y))]
    calc
      _ = ∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D,
          ∏ u, R u (replicaAtSite u (e x)) (replicaAtSite u (e y)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact (e.sum_comp (fun y ↦ ∏ u, R u (replicaAtSite u (e x)) (replicaAtSite u y))).symm
      _ = _ := by simp_rw [hprod, Finset.sum_neg_distrib]; rfl
  have hantisym : replicaContraction (Function.update M w (X - Y)) = 2 * replicaContraction M := by
    rw [show X - Y = (X - 1) - (Y - 1) by abel, replicaContraction_update_sub,
      ← hMw, Function.update_eq_self, ← show R = Function.update M w (Y - 1) from rfl,
      hswap, sub_neg_eq_add, two_mul]
  change (normalizedReplicaContraction (Function.update M w (X - Y))).re =
    2 * (normalizedReplicaContraction M).re
  rw [normalizedReplicaContraction, normalizedReplicaContraction, hantisym, mul_div_assoc]
  exact Complex.re_ofReal_mul 2 _

/-- A support whose holes lie in different components contributes zero. -/
theorem crossRatioTwoHoleActivity_eq_zero_of_separated (A : SiteRows G D p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S)
    (hsep : w ∉ replicaRootComponent G (S.erase v) v) :
    crossRatioTwoHoleActivity A U S v w = 0 := by
  have hB : replicaRootComponent G (S.erase v) v ⊆ Finset.univ.erase w := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h ↦ hsep (h ▸ hx), Finset.mem_univ _⟩
  rw [crossRatioTwoHoleActivity_eq_two_mul A U S v w hvw hv hw, crossRatioRootActivity,
    normalizedReplicaContraction, replicaActivity_eq_zero_of_rootComponent_subset _ _ _ _ _ hB,
    zero_div, Complex.zero_re, mul_zero]

private theorem normalized_activityOperators (A : SiteRows G D p) (U : Finset V) :
    doubleContraction (activityOperators A U) / (D : ℂ) ^ Fintype.card (Edge G) =
      (partialContraction A U : ℂ) := by
  have h := finite_double_layer_summation (K := Edge G → Fin D)
    (fun v ↦ (Finset.univ : Finset (Fin p ⊕ SiteIndex G D v)))
    (fun v s η ↦ partialAmplitude A U v s (atSite v η))
  have he : _ = doubleContraction (activityOperators A U) := h.trans (by
    unfold doubleContraction
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.prod_congr rfl fun v _ ↦ ?_
    exact partialAmplitude_gram A U v (atSite v i) (atSite v j))
  unfold partialContraction
  rw [← he, Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

private theorem truncate_activityOperators (A : SiteRows G D p) (U X : Finset V) :
    truncateOperators (activityOperators A U) X = activityOperators A (U ∩ X) := by
  funext u
  by_cases hu : u ∈ X <;> simp [truncateOperators, activityOperators, hu]

private theorem crossRatioRootActivity_eq_zero (A : SiteRows G D p) (U S : Finset V) (v w : V)
    (hS : ¬S ⊆ insert v (insert w U)) :
    crossRatioRootActivity A U S v w = 0 := by
  obtain ⟨x, hxS, hx⟩ := Finset.not_subset.mp hS
  have hxv : x ≠ v := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
  have hxU : x ∉ insert w U := fun h ↦ hx (Finset.mem_insert_of_mem h)
  let M := replicaActivity (activityOperators A (insert w U)) (Finset.univ.erase w)
    (S.erase v) v (activeGram A v)
  have hMx : M x = 0 := by
    have hxErase : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hxS⟩
    simp only [M, replicaActivity, Function.update_of_ne hxv, hxErase,
      ite_true, activityOperators, hxU, ite_false, ite_self, replicaTensor_one, sub_self]
  have hM : replicaContraction M = 0 := by
    unfold replicaContraction
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hMx, Matrix.zero_apply])
  change (replicaContraction M / _).re = 0
  rw [hM, zero_div, Complex.zero_re]

/-- The cross-ratio numerator is a sum over the connected supports
joining the two holes, with the squared exterior contraction. -/
theorem partialContraction_determinant_eq_connectedSum (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hw : w ∉ U) :
    let F := partialContraction A
    F (insert v (insert w U)) * F U - F (insert v U) * F (insert w U) =
      ∑ S ∈ crossRatioSupports G U v w, crossRatioRootActivity A U S v w *
        F (U ∩ componentExterior G S) ^ 2 := by
  intro F
  let B := (Finset.univ : Finset V).erase w
  let M := activityOperators A (insert w U)
  let K := activeGram A v
  have hB : v ∈ B := Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩
  have hN : (fun x ↦ if x ∈ B then M x else 1) = activityOperators A U := by
    funext x
    by_cases hx : x = w
    · subst x
      simp [B, activityOperators, hw]
    · simp [B, M, activityOperators, hx]
  have hdet := replicaFull_eq_determinant M B v hB K
  dsimp only at hdet
  rw [hN, ← activityOperators_insert A (insert w U) v, ← activityOperators_insert A U v] at hdet
  have hnormalized :
      (normalizedReplicaContraction (replicaFull M B v K)).re =
        F (insert v (insert w U)) * F U - F (insert v U) * F (insert w U) := by
    rw [normalizedReplicaContraction, hdet, sub_div, pow_two,
      ← div_mul_div_comm, ← div_mul_div_comm]
    simp only [M, normalized_activityOperators, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, mul_zero, sub_zero, F]
    ring
  rw [← hnormalized, normalizedReplicaFull_resum M B v K hD, Complex.re_sum]
  let f (S : Finset V) :=
    (normalizedReplicaContraction (replicaActivity M B (S.erase v) v K) *
      ((doubleContraction (truncateOperators M (componentExterior G S)) /
        (D : ℂ) ^ Fintype.card (Edge G)) *
      (doubleContraction (truncateOperators M (B ∩ componentExterior G S)) /
        (D : ℂ) ^ Fintype.card (Edge G)))).re
  change (∑ S ∈ exteriorRootComponents G B v, f S) = _
  calc
    _ = ∑ S ∈ crossRatioSupports G U v w, f S := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro S hS hExcluded
      have h : ¬S ⊆ insert v (insert w U) := fun h ↦ hExcluded (Finset.mem_filter.mpr ⟨hS, h⟩)
      have hz := crossRatioRootActivity_eq_zero A U S v w h
      change (normalizedReplicaContraction (replicaActivity M B (S.erase v) v K)).re = 0 at hz
      simp only [f, M, truncate_activityOperators, normalized_activityOperators,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      change crossRatioRootActivity A U S v w * _ = 0
      rw [show crossRatioRootActivity A U S v w = 0 from hz, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hwS := ((mem_crossRatioSupports U v w S).mp hS).2.1
      have hwE : w ∉ componentExterior G S := fun h ↦ ((mem_componentExterior G S w).mp h).1 hwS
      have hE : insert w U ∩ componentExterior G S = U ∩ componentExterior G S := by
        ext x
        by_cases hx : x = w
        · subst x
          simp [hwE]
        · simp [hx]
      have hBE : B ∩ componentExterior G S = componentExterior G S := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h ↦ hwE (h ▸ hx), Finset.mem_univ _⟩
      simp only [f, hBE, M, truncate_activityOperators, hE, normalized_activityOperators,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, pow_two]
      rfl

/-- Divide the connected numerator by the two one-hole contractions. -/
theorem partialContraction_crossRatio_sub_one_eq_connectedSum (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hw : w ∉ U)
    (hv_pos : partialContraction A (insert v U) ≠ 0) (hw_pos : partialContraction A (insert w U) ≠ 0) :
    let F := partialContraction A
    F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U)) - 1 =
      (∑ S ∈ crossRatioSupports G U v w, crossRatioRootActivity A U S v w *
        F (U ∩ componentExterior G S) ^ 2) / (F (insert v U) * F (insert w U)) := by
  intro F
  rw [← partialContraction_determinant_eq_connectedSum A hD U v w hvw hw, sub_div,
    div_self (mul_ne_zero hv_pos hw_pos)]

/-- The cross-ratio numerator with the manuscript's two marked insertions. -/
theorem partialContraction_determinant_eq_twoHoleSum (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    let F := partialContraction A
    F (insert v (insert w U)) * F U - F (insert v U) * F (insert w U) =
      (1 / 2 : ℝ) * ∑ S ∈ crossRatioSupports G U v w, crossRatioTwoHoleActivity A U S v w *
        F (U ∩ componentExterior G S) ^ 2 := by
  intro F
  rw [partialContraction_determinant_eq_connectedSum A hD U v w hvw hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hwS := ((mem_crossRatioSupports U v w S).mp hS).2.1
  rw [crossRatioTwoHoleActivity_eq_two_mul A U S v w hvw hv hwS]
  ring

/-- The normalized determinant in `fd:prop:identity`. -/
theorem partialContraction_normalizedDeterminant_eq_twoHoleSum (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    let F := partialContraction A
    (F (insert v (insert w U)) * F U - F (insert v U) * F (insert w U)) / (F U) ^ 2 =
      (1 / 2 : ℝ) * ∑ S ∈ crossRatioSupports G U v w, crossRatioTwoHoleActivity A U S v w *
        (F (U ∩ componentExterior G S) / F U) ^ 2 := by
  intro F
  rw [partialContraction_determinant_eq_twoHoleSum A hD U v w hvw hv hw, mul_div_assoc,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [div_pow, mul_div_assoc]

/-- The connecting-support expansion of the actual relative change `Q-1`. -/
theorem partialContraction_crossRatio_sub_one_eq_twoHoleSum (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    (hv_pos : partialContraction A (insert v U) ≠ 0) (hw_pos : partialContraction A (insert w U) ≠ 0) :
    let F := partialContraction A
    F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U)) - 1 =
      ((1 / 2 : ℝ) * ∑ S ∈ crossRatioSupports G U v w, crossRatioTwoHoleActivity A U S v w *
        F (U ∩ componentExterior G S) ^ 2) / (F (insert v U) * F (insert w U)) := by
  intro F
  rw [← partialContraction_determinant_eq_twoHoleSum A hD U v w hvw hv hw, sub_div,
    div_self (mul_ne_zero hv_pos hw_pos)]

end

end PEPSProofs.ReadoutBorn

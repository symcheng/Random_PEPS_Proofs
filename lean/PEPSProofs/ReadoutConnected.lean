import PEPSProofs.ReadoutReplica
import PEPSProofs.ReadoutPositive

/-! Expanding the two-replica determinant in site supports and discarding
the terms with no connection from the root to the exterior. -/

open ManyBody (Edge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

theorem replicaContraction_tensor (M N : SiteOperators G D) :
    replicaContraction (fun w ↦ replicaTensor (M w) (N w)) = doubleContraction M * doubleContraction N := by
  let K := Edge G → Fin D
  let f (x y : K) := ∏ w, M w (atSite w x) (atSite w y)
  let g (x y : K) := ∏ w, N w (atSite w x) (atSite w y)
  let e := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ Fin D) (fun _ ↦ Fin D)
  have h_product (x y : ReplicaLabels G D) :
      (∏ w, replicaTensor (M w) (N w) (replicaAtSite w x) (replicaAtSite w y)) =
        f (e x).1 (e y).1 * g (e x).2 (e y).2 := by
    simp only [f, g, e, replicaTensor, Matrix.of_apply, replicaAtSite,
      Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
  simp only [replicaContraction, doubleContraction, h_product]
  change (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, f (e x).1 (e y).1 * g (e x).2 (e y).2) =
    (∑ x : K, ∑ y : K, f x y) * ∑ x : K, ∑ y : K, g x y
  have h_inner (x : ReplicaLabels G D) :
      (∑ y : ReplicaLabels G D, f (e x).1 (e y).1 * g (e x).2 (e y).2) =
        ∑ y : K × K, f (e x).1 y.1 * g (e x).2 y.2 :=
    e.sum_comp (fun y : K × K ↦ f (e x).1 y.1 * g (e x).2 y.2)
  simp_rw [h_inner]
  rw [e.sum_comp (fun x : K × K ↦ ∑ y : K × K, f x.1 y.1 * g x.2 y.2)]
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have h_sum (x : K) :
      (∑ x' : K, ∑ y : K, f x y * ∑ y' : K, g x' y') =
        (∑ y : K, f x y) * ∑ x' : K, ∑ y' : K, g x' y' := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ h_sum x

theorem replicaContraction_update_sub (M : ReplicaOperators G D) (v : V)
    (X Y : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ) :
    replicaContraction (Function.update M v (X - Y)) =
      replicaContraction (Function.update M v X) - replicaContraction (Function.update M v Y) := by
  unfold replicaContraction
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self, Matrix.sub_apply]
  have h (w : V) (hw : w ∈ Finset.univ.erase v) (Z : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ) :
      Function.update M v Z w = M w := Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
  simp_rw [Finset.prod_congr rfl (fun w hw ↦ congrFun (congrFun (h w hw _) _) _)]
  ring

/-- The unexpanded comparison network. Outside `B` its second replica is
the identity, and at `v` the insertion is antisymmetric. -/
def replicaFull (M : SiteOperators G D) (B : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) : ReplicaOperators G D :=
  Function.update (fun w ↦ replicaTensor (M w) (if w ∈ B then M w else 1)) v
    (replicaTensor K (M v) - replicaTensor (M v) K)

theorem replicaFull_eq_determinant (M : SiteOperators G D) (B : Finset V) (v : V) (hv : v ∈ B)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    let N : SiteOperators G D := fun w ↦ if w ∈ B then M w else 1
    replicaContraction (replicaFull M B v K) =
      doubleContraction (Function.update M v K) * doubleContraction N -
        doubleContraction M * doubleContraction (Function.update N v K) := by
  intro N
  have h_left : Function.update (fun w ↦ replicaTensor (M w) (N w)) v (replicaTensor K (M v)) =
      (fun w ↦ replicaTensor (Function.update M v K w) (N w)) := by
    funext w
    by_cases h : w = v
    · subst w
      simp [N, hv]
    · simp only [Function.update_of_ne h]
  have h_right : Function.update (fun w ↦ replicaTensor (M w) (N w)) v (replicaTensor (M v) K) =
      (fun w ↦ replicaTensor (M w) (Function.update N v K w)) := by
    funext w
    by_cases h : w = v
    · subst w
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  change replicaContraction (Function.update (fun w ↦ replicaTensor (M w) (N w)) v _) = _
  rw [replicaContraction_update_sub, h_left, h_right, replicaContraction_tensor, replicaContraction_tensor]

theorem replicaFull_sum_activity (M : SiteOperators G D) (B : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    replicaContraction (replicaFull M B v K) =
      ∑ T ∈ (Finset.univ.erase v).powerset, replicaContraction (replicaActivity M B T v K) := by
  let P := (Finset.univ : Finset V).erase v
  have hprod (x y : ReplicaLabels G D) :
      (∏ w, replicaFull M B v K w (replicaAtSite w x) (replicaAtSite w y)) =
        ∑ T ∈ P.powerset, ∏ w, replicaActivity M B T v K w (replicaAtSite w x) (replicaAtSite w y) := by
    let i (w : V) := replicaAtSite w x
    let j (w : V) := replicaAtSite w y
    let b (w : V) := replicaTensor (M w) (if w ∈ B then M w else 1) (i w) (j w)
    let diag (w : V) := (1 : Matrix (ReplicaIndex G D w) (ReplicaIndex G D w) ℂ) (i w) (j w)
    let k := (replicaTensor K (M v) - replicaTensor (M v) K) (i v) (j v)
    have h_full : (∏ w, replicaFull M B v K w (i w) (j w)) = (∏ w ∈ P, b w) * k := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
      unfold replicaFull
      rw [Function.update_self]
      refine congrArg (· * k) (Finset.prod_congr rfl fun w hw ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    have h_defect (T : Finset V) : (∏ w, replicaActivity M B T v K w (i w) (j w)) =
        (∏ w ∈ P, if w ∈ T then b w - diag w else diag w) * k := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
      unfold replicaActivity
      rw [Function.update_self]
      refine congrArg (· * k) (Finset.prod_congr rfl fun w hw ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      by_cases hwT : w ∈ T <;> simp only [hwT, ite_true, ite_false, b, diag, Matrix.sub_apply]
    change (∏ w, replicaFull M B v K w (i w) (j w)) =
      ∑ T ∈ P.powerset, ∏ w, replicaActivity M B T v K w (i w) (j w)
    rw [h_full]
    simp_rw [h_defect, ← Finset.sum_mul]
    refine congrArg (· * k) ?_
    have h_b (w : V) : b w = (b w - diag w) + diag w := by ring
    conv_lhs => rw [show (∏ w ∈ P, b w) = (∏ w ∈ P, ((b w - diag w) + diag w)) from
      Finset.prod_congr rfl (fun w _ ↦ h_b w)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTP := Finset.mem_powerset.mp hT
    let a (w : V) := if w ∈ T then b w - diag w else diag w
    change (∏ w ∈ T, (b w - diag w)) * (∏ w ∈ P \ T, diag w) = ∏ w ∈ P, a w
    rw [← Finset.prod_sdiff (f := a) hTP, mul_comm (∏ w ∈ P \ T, a w)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
      (Finset.prod_congr rfl fun w hw ↦ ?_)
    · simp [a, hw]
    · simp [a, (Finset.mem_sdiff.mp hw).2]
  simp only [replicaContraction, hprod]
  let f (x y : ReplicaLabels G D) (T : Finset V) :=
    ∏ w, replicaActivity M B T v K w (replicaAtSite w x) (replicaAtSite w y)
  change (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, ∑ T ∈ P.powerset, f x y T) =
    ∑ T ∈ P.powerset, ∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, f x y T
  calc
    _ = ∑ x : ReplicaLabels G D, ∑ T ∈ P.powerset, ∑ y : ReplicaLabels G D, f x y T :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Only supports that connect the root to the exterior remain in the sum. -/
theorem replicaFull_sum_exterior_activity (M : SiteOperators G D) (B : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    replicaContraction (replicaFull M B v K) =
      ∑ T ∈ ((Finset.univ.erase v).powerset.filter (fun T ↦ ¬replicaRootComponent G T v ⊆ B)),
        replicaContraction (replicaActivity M B T v K) := by
  rw [replicaFull_sum_activity]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro T hT h_excluded
  have h_interior : replicaRootComponent G T v ⊆ B := by
    by_contra h
    exact h_excluded (Finset.mem_filter.mpr ⟨hT, h⟩)
  exact replicaActivity_eq_zero_of_rootComponent_subset M B T v K h_interior

private theorem weightedOperators_extend (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∈ U) (a : Fin 2) :
    weightedOperators A (effectWeight q (extendReport h v a)) U = Function.update
      (weightedOperators A (effectWeight q h) U) v (weightedGram A (fun _ ↦ flipWeight q a) v) := by
  funext w
  by_cases h : w = v
  · subst w
    simp [weightedOperators, hv, extendReport, effectWeight, weightedGram]
  · simp [weightedOperators, extendReport, effectWeight, weightedGram, Function.update_of_ne h]

/-- The actual noisy weighted determinant is the normalized, connected
two-replica sum. The namespace's finite model uses the original graph edges. -/
theorem contraction_determinant_eq_exterior_sum (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (B : Finset V) (v : V) (hv : v ∈ B) (a : Fin 2) :
    let M := weightedOperators A (effectWeight q h) Finset.univ
    let K := weightedGram A (fun _ ↦ flipWeight q a) v
    contraction A q (extendReport h v a) Finset.univ * contraction A q h B -
        contraction A q h Finset.univ * contraction A q (extendReport h v a) B =
      (∑ T ∈ ((Finset.univ.erase v).powerset.filter (fun T ↦ ¬replicaRootComponent G T v ⊆ B)),
        replicaContraction (replicaActivity M B T v K)).re / ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2 := by
  intro M K
  let N := weightedOperators A (effectWeight q h) B
  have hN : (fun w ↦ if w ∈ B then M w else 1) = N := by
    funext w
    simp [M, N, weightedOperators]
  have hFull := replicaFull_eq_determinant M B v hv K
  change replicaContraction (replicaFull M B v K) = _ at hFull
  rw [hN] at hFull
  rw [← replicaFull_sum_exterior_activity, hFull]
  have h_update_full := weightedOperators_extend A q h Finset.univ v (Finset.mem_univ _) a
  have h_update_local := weightedOperators_extend A q h B v hv a
  change weightedOperators A (effectWeight q (extendReport h v a)) Finset.univ = Function.update M v K
    at h_update_full
  change weightedOperators A (effectWeight q (extendReport h v a)) B = Function.update N v K
    at h_update_local
  rw [← h_update_full, ← h_update_local]
  have hM : (doubleContraction M).im = 0 :=
    doubleContraction_weightedOperators_im A _ (effectWeight_nonneg hq hq₁ _) _
  have hN_im : (doubleContraction N).im = 0 :=
    doubleContraction_weightedOperators_im A _ (effectWeight_nonneg hq hq₁ _) _
  simp only [Complex.sub_re, Complex.mul_re, hM, hN_im, mul_zero, zero_mul, sub_zero]
  unfold contraction contractWeights normalizedContraction
  rw [pow_two, div_mul_div_comm, div_mul_div_comm, sub_div]

end PEPSProofs.ReadoutBorn

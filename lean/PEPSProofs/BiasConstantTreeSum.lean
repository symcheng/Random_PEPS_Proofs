import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-! Finite elimination of spins in order of decreasing distance from
the root in the proof of `bias:prop:partialsix`. -/

namespace PEPSProofs.BiasConstant

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Exchange a spare spin with the one at a specified vertex. -/
private theorem sum_exchange (v : V) (f : (V → S) → ℝ) :
    (∑ x : V → S, ∑ y : S, f (Function.update x v y)) =
      (Fintype.card S : ℝ) * ∑ x, f x := by
  classical
  let swap : (V → S) × S → (V → S) × S := fun z ↦ (Function.update z.1 v z.2, z.1 v)
  have inv : Function.Involutive swap := by
    intro z
    simp [swap]
  let e := inv.toPerm
  rw [← Fintype.sum_prod_type' (fun x y ↦ f (Function.update x v y))]
  change (∑ z, f (e z).1) = _
  rw [Equiv.sum_comp e (fun z ↦ f z.1), Fintype.sum_prod_type]
  simp [Finset.mul_sum]

private theorem sum_remove_vertex (q : V → (V → S) → ℝ) (b : V → ℝ)
    (hq : ∀ v x, 0 ≤ q v x) (hs : ∀ v x, ∑ y : S, q v (Function.update x v y) ≤ b v)
    (T : Finset V) (v : V) (hv : v ∈ T)
    (hi : ∀ u ∈ T.erase v, ∀ x y, q u (Function.update x v y) = q u x) :
    (Fintype.card S : ℝ) * (∑ x, ∏ u ∈ T, q u x) ≤
      b v * (∑ x, ∏ u ∈ T.erase v, q u x) := by
  classical
  rw [← sum_exchange v (fun x ↦ ∏ u ∈ T, q u x), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h (y : S) : (∏ u ∈ T, q u (Function.update x v y)) =
      q v (Function.update x v y) * ∏ u ∈ T.erase v, q u x := by
    rw [← Finset.mul_prod_erase T _ hv]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun u hu ↦ hi u hu x y)
  simp_rw [h, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs v x) (Finset.prod_nonneg fun u _ ↦ hq u x)

private theorem sum_ranked_subset (r : V → ℕ) (q : V → (V → S) → ℝ) (b : V → ℝ)
    (hq : ∀ v x, 0 ≤ q v x) (hb : ∀ v, 0 ≤ b v)
    (hs : ∀ v x, ∑ y : S, q v (Function.update x v y) ≤ b v)
    (hi : ∀ u v, u ≠ v → r u ≤ r v → ∀ x y, q u (Function.update x v y) = q u x)
    (T : Finset V) :
    (Fintype.card S : ℝ) ^ T.card * (∑ x, ∏ u ∈ T, q u x) ≤
      (∏ u ∈ T, b u) * (Fintype.card (V → S) : ℝ) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨v, hv, hm⟩ := T.exists_max_image r hT
    have he := sum_remove_vertex q b hq hs T v hv fun u hu ↦
      hi u v (Finset.mem_erase.mp hu).1 (hm u (Finset.mem_erase.mp hu).2)
    have hk := ih (T.erase v) (Finset.erase_ssubset hv)
    rw [← Finset.card_erase_add_one hv, pow_succ, mul_assoc, ← Finset.mul_prod_erase T b hv]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk (hb v)

/-- A product of nonnegative kernels sums to at most the product of their
row bounds, provided each kernel depends only on its spin and earlier spins. -/
theorem sum_ranked_kernels [Nonempty S] (r : V → ℕ) (q : V → (V → S) → ℝ) (b : V → ℝ)
    (hq : ∀ v x, 0 ≤ q v x) (hb : ∀ v, 0 ≤ b v)
    (hs : ∀ v x, ∑ y : S, q v (Function.update x v y) ≤ b v)
    (hi : ∀ u v, u ≠ v → r u ≤ r v → ∀ x y, q u (Function.update x v y) = q u x) :
    (∑ x, ∏ u, q u x) ≤ ∏ u, b u := by
  classical
  have h := sum_ranked_subset r q b hq hb hs hi Finset.univ
  rw [Finset.card_univ, Fintype.card_fun, Nat.cast_pow, mul_comm (∏ u, b u)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end PEPSProofs.BiasConstant

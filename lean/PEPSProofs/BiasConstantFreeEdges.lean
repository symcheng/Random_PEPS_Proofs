import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! The cyclic row sum in `fd:sec:sevencount`, with the edge coefficient
for the parameters of `bias:eq:contourcriterion`. -/

namespace PEPSProofs.BiasConstant

/-- Keep just the empty subset in the expansion over free edges. After
summing the spins, every other term is nonnegative because each vertex
contributes a moment of order zero, one or two. -/
theorem free_edges {V : Type*} [Fintype V] [DecidableEq V] (e : Equiv.Perm V)
    (E : Finset V) (f : V → Bool → ℝ) (g : Bool → ℝ) (hf : ∀ v s, 0 ≤ f v s)
    (hg : ∀ v, v ∈ E ∨ e.symm v ∈ E → 0 ≤ ∑ s : Bool, f v s * g s) :
    (∏ v, ∑ s, f v s) ≤ ∑ x : V → Bool, (∏ v, f v (x v)) *
      ∏ v ∈ E, (1 + (5 / 36 : ℝ) * g (x v) * g (x (e v))) := by
  let w (T : Finset V) (v : V) (s : Bool) :=
    f v s * ((if v ∈ T then g s else 1) * (if e.symm v ∈ T then g s else 1))
  have regroup (T : Finset V) (x : V → Bool) :
      (∏ v, f v (x v)) * (∏ v ∈ T, (5 / 36 : ℝ) * g (x v) * g (x (e v))) =
        (5 / 36 : ℝ) ^ T.card * ∏ v, w T v (x v) := by
    have hin : (∏ v, if e.symm v ∈ T then g (x v) else 1) = ∏ v ∈ T, g (x (e v)) := by
      rw [← Equiv.prod_comp e]
      simp
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem,
      Finset.univ_inter, hin]
    ac_rfl
  have hpos (T : Finset V) (hT : T ∈ E.powerset) :
      0 ≤ (5 / 36 : ℝ) ^ T.card * ∏ v, ∑ s, w T v s := by
    have hs := Finset.mem_powerset.mp hT
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ ↦ ?_)
    by_cases h : v ∈ T <;> by_cases h' : e.symm v ∈ T
    · simp only [w, h, h', ↓reduceIte]
      exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hf v s) (mul_self_nonneg _)
    · simpa [w, h, h'] using hg v (.inl (hs h))
    · simpa [w, h, h'] using hg v (.inr (hs h'))
    · simp only [w, h, h', ↓reduceIte, mul_one]
      exact Finset.sum_nonneg fun s _ ↦ hf v s
  simp_rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [regroup, ← Finset.mul_sum, ← Fintype.prod_sum]
  simpa [w] using Finset.single_le_sum hpos (Finset.empty_mem_powerset E)

end PEPSProofs.BiasConstant

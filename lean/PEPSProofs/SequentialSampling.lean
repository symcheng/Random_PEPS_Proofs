import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Total variation of finite sequential laws from errors averaged under
the exact history. The kernel may depend on the entire prefix. -/

open scoped BigOperators

namespace PEPSProofs.SequentialSampling

variable {α : Type*} [Fintype α]

/-- The usual finite total variation distance between probability masses. -/
noncomputable def finiteTV (P Q : α → ℝ) : ℝ := (∑ a, |P a - Q a|) / 2

/-- The law obtained by appending one draw at a time. -/
def transcript (K : ∀ n : ℕ, (Fin n → α) → α → ℝ) :
    (n : ℕ) → (Fin n → α) → ℝ
  | 0, _ => 1
  | n + 1, h => transcript K n (Fin.init h) * K n (Fin.init h) (h (Fin.last n))

omit [Fintype α] in
@[simp] theorem transcript_snoc (K : ∀ n : ℕ, (Fin n → α) → α → ℝ) {n : ℕ}
    (h : Fin n → α) (a : α) : transcript K (n + 1) (Fin.snoc h a) = transcript K n h * K n h a := by
  simp only [transcript, Fin.init_snoc, Fin.snoc_last]

private theorem sum_snoc {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ h, f h = ∑ h : Fin n → α, ∑ a : α, f (Fin.snoc h a) := by
  let e := (Equiv.prodComm (Fin n → α) α).trans (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α))
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

omit [Fintype α] in
theorem transcript_nonneg (K : ∀ n : ℕ, (Fin n → α) → α → ℝ)
    (hK : ∀ n h a, 0 ≤ K n h a) (n : ℕ) (h : Fin n → α) : 0 ≤ transcript K n h := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih (Fin.init h)) (hK _ _ _)

theorem sum_transcript (K : ∀ n : ℕ, (Fin n → α) → α → ℝ)
    (hK : ∀ n h, ∑ a, K n h a = 1) (n : ℕ) : ∑ h, transcript K n h = 1 := by
  induction n with
  | zero => simp [transcript]
  | succ n ih =>
    rw [sum_snoc]
    simp only [transcript_snoc, ← Finset.mul_sum, hK, mul_one, ih]

/-- Replace one conditional using its error under the true prefix law.
The remaining term is the error that was already present in the prefix. -/
theorem finiteTV_transcript_succ_le (P Q : ∀ n : ℕ, (Fin n → α) → α → ℝ)
    (hP : ∀ n h a, 0 ≤ P n h a) (hQ : ∀ n h a, 0 ≤ Q n h a)
    (hQsum : ∀ n h, ∑ a, Q n h a = 1) (n : ℕ) :
    finiteTV (transcript P (n + 1)) (transcript Q (n + 1)) ≤
      finiteTV (transcript P n) (transcript Q n) +
        ∑ h, transcript P n h * finiteTV (P n h) (Q n h) := by
  let p := transcript P n
  let q := transcript Q n
  have hstep (h : Fin n → α) (a : α) :
      |p h * P n h a - q h * Q n h a| ≤
        |p h - q h| * Q n h a + p h * |P n h a - Q n h a| := by
    have he : p h * P n h a - q h * Q n h a =
        (p h - q h) * Q n h a + p h * (P n h a - Q n h a) := by ring
    have hp : 0 ≤ p h := transcript_nonneg P hP n h
    rw [he]
    simpa only [abs_mul, abs_of_nonneg (hQ n h a), abs_of_nonneg hp]
      using abs_add_le ((p h - q h) * Q n h a) (p h * (P n h a - Q n h a))
  unfold finiteTV
  rw [sum_snoc]
  simp only [transcript_snoc]
  calc
    _ ≤ (∑ h, ∑ a, (|p h - q h| * Q n h a + p h * |P n h a - Q n h a|)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun a _ ↦ hstep h a)
        (by norm_num)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hQsum, mul_one,
        div_eq_mul_inv, Finset.sum_mul, add_mul, p, q]
      simp only [mul_assoc, Finset.sum_mul]

/-- The full total variation is at most the sum of the averaged one-step
errors, for any finite outcome alphabet. -/
theorem finiteTV_transcript_le (P Q : ∀ n : ℕ, (Fin n → α) → α → ℝ)
    (hP : ∀ n h a, 0 ≤ P n h a) (hQ : ∀ n h a, 0 ≤ Q n h a)
    (hQsum : ∀ n h, ∑ a, Q n h a = 1) (k : ℕ) :
    finiteTV (transcript P k) (transcript Q k) ≤
      ∑ n ∈ Finset.range k, ∑ h, transcript P n h * finiteTV (P n h) (Q n h) := by
  induction k with
  | zero => simp [finiteTV, transcript]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (finiteTV_transcript_succ_le P Q hP hQ hQsum k).trans (add_le_add_left ih _)

end PEPSProofs.SequentialSampling

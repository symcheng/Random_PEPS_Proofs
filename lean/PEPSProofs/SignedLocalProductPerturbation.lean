import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stability of the padded column sweep in `app:separatortubes`,
the tube construction for `thm:separatorwire`. The spaces may vary
as more physical outputs are emitted. The input estimates concern
the padded column and cap operators, including the two endpoints. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Ordered composition, with the first cap acting first. -/
def columnSweep (A : ∀ i, E i →L[𝕜] E (i + 1)) : ∀ n, E 0 →L[𝕜] E n
  | 0 => ContinuousLinearMap.id 𝕜 (E 0)
  | n + 1 => (A n).comp (columnSweep A n)

/-- Telescoping for arbitrary stepwise bounds. Both the perturbed maps
`A` and the reference maps `B` are majorized by `c`. -/
theorem columnSweep_norms (A B : ∀ i, E i →L[𝕜] E (i + 1)) (c d : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i < n, 1 ≤ c i) (hA : ∀ i < n, ‖A i‖ ≤ c i)
    (hB : ∀ i < n, ‖B i‖ ≤ c i) (hd : ∀ i < n, ‖A i - B i‖ ≤ d i) :
    ‖columnSweep A n‖ ≤ ∏ i ∈ range n, c i ∧
    ‖columnSweep A n - columnSweep B n‖ ≤
      (∑ i ∈ range n, d i) * ∏ i ∈ range n, c i := by
  induction n with
  | zero =>
    simp only [columnSweep, range_zero, prod_empty, sub_self, norm_zero, sum_empty, zero_mul]
    exact ⟨ContinuousLinearMap.norm_id_le, le_rfl⟩
  | succ n ih =>
    obtain ⟨hU, hD⟩ := ih (fun i hi ↦ hc i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hA i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hB i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
    let U := columnSweep A n
    let V := columnSweep B n
    let P := ∏ i ∈ range n, c i
    let S := ∑ i ∈ range n, d i
    have hcn := hc n n.lt_succ_self
    have hc₀ : 0 ≤ c n := zero_le_one.trans hcn
    have hd₀ := (norm_nonneg _).trans (hd n n.lt_succ_self)
    have hP : 0 ≤ P := (norm_nonneg _).trans hU
    simp only [prod_range_succ, sum_range_succ, columnSweep]
    constructor
    · exact ((A n).opNorm_comp_le U).trans
        ((mul_le_mul (hA n n.lt_succ_self) hU (norm_nonneg _) hc₀).trans_eq (mul_comm _ _))
    · have hsplit : (A n).comp U - (B n).comp V =
          (A n - B n).comp U + (B n).comp (U - V) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
      change ‖(A n).comp U - (B n).comp V‖ ≤ _
      rw [hsplit]
      calc
        _ ≤ ‖(A n - B n).comp U‖ + ‖(B n).comp (U - V)‖ := norm_add_le _ _
        _ ≤ d n * P + c n * (S * P) := add_le_add
          (((A n - B n).opNorm_comp_le U).trans
            (mul_le_mul (hd n n.lt_succ_self) hU (norm_nonneg _) hd₀))
          (((B n).opNorm_comp_le (U - V)).trans
            (mul_le_mul (hB n n.lt_succ_self) hD (norm_nonneg _) hc₀))
        _ ≤ c n * (d n * P) + c n * (S * P) :=
          add_le_add (le_mul_of_one_le_left (mul_nonneg hd₀ hP) hcn) le_rfl
        _ = (S + d n) * (P * c n) := by ring

/-- In the tube application, take `b = 2` at the two endpoints and
`b = 1` elsewhere. Here `γ` bounds the **sum of operator errors**,
allowing the endpoint and nonendpoint tolerances to differ. -/
theorem columnSweep_perturbation (A B : ∀ i, E i →L[𝕜] E (i + 1)) (b d : ℕ → ℝ)
    (n : ℕ) {γ : ℝ} (hb : ∀ i < n, 1 ≤ b i) (hB : ∀ i < n, ‖B i‖ ≤ b i)
    (hd : ∀ i < n, ‖A i - B i‖ ≤ d i) (hp : ∏ i ∈ range n, b i ≤ 4)
    (hs : ∑ i ∈ range n, d i ≤ γ) :
    ‖columnSweep A n‖ ≤ 4 * Real.exp γ ∧
    ‖columnSweep A n - columnSweep B n‖ ≤ 4 * γ * Real.exp γ := by
  have hd₀ (i) (hi : i < n) : 0 ≤ d i := (norm_nonneg _).trans (hd i hi)
  have hbc (i) (hi : i < n) : b i ≤ b i + d i := le_add_of_nonneg_right (hd₀ i hi)
  have hc (i) (hi : i < n) : 1 ≤ b i + d i := (hb i hi).trans (hbc i hi)
  have hA (i) (hi : i < n) : ‖A i‖ ≤ b i + d i := by
    linarith only [norm_sub_norm_le (A i) (B i), hB i hi, hd i hi]
  obtain ⟨hU, hD⟩ := columnSweep_norms A B (fun i ↦ b i + d i) d n hc hA
    (fun i hi ↦ (hB i hi).trans (hbc i hi)) hd
  have hprod : ∏ i ∈ range n, (b i + d i) ≤ 4 * Real.exp γ := by
    calc
      _ ≤ ∏ i ∈ range n, b i * Real.exp (d i) := by
        refine prod_le_prod₀ (fun i hi ↦ zero_le_one.trans (hc i (mem_range.mp hi))) ?_
        intro i hi
        have hi' := mem_range.mp hi
        have hbi := hb i hi'
        calc
          _ ≤ b i + b i * d i := add_le_add le_rfl (le_mul_of_one_le_left (hd₀ i hi') hbi)
          _ = b i * (d i + 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (zero_le_one.trans hbi)
      _ = (∏ i ∈ range n, b i) * Real.exp (∑ i ∈ range n, d i) := by
        rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := mul_le_mul hp (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le (by norm_num)
  have hγ := (sum_nonneg (fun i hi ↦ hd₀ i (mem_range.mp hi))).trans hs
  refine ⟨hU.trans hprod, hD.trans ?_⟩
  exact (mul_le_mul hs hprod ((norm_nonneg _).trans hU) hγ).trans_eq (by ring)

/-- The relative Gram sandwich, tested on every input vector.
Only a lower bound on the reference scalar is needed. -/
theorem gram_sandwich_of_opNorm_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (V V₀ : X →L[𝕜] Y) {η z : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : 1 / 2 ≤ z)
    (href : ∀ x, ‖V₀ x‖ ^ 2 = z * ‖x‖ ^ 2) (hd : ‖V - V₀‖ ≤ η / 8) (x : X) :
    (1 - η) * z * ‖x‖ ^ 2 ≤ ‖V x‖ ^ 2 ∧ ‖V x‖ ^ 2 ≤ (1 + η) * z * ‖x‖ ^ 2 := by
  have hx : ‖x‖ ≤ 2 * ‖V₀ x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [href x, mul_le_mul_of_nonneg_right hz (sq_nonneg ‖x‖), sq_nonneg ‖x‖]
  have hdiff : |‖V x‖ - ‖V₀ x‖| ≤ η / 4 * ‖V₀ x‖ := by
    calc
      _ ≤ ‖(V - V₀) x‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖V - V₀‖ * ‖x‖ := (V - V₀).le_opNorm x
      _ ≤ η / 8 * (2 * ‖V₀ x‖) := mul_le_mul hd hx (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ‖V x‖ + ‖V₀ x‖ ≤ 4 * ‖V₀ x‖ := by
    linarith only [(abs_le.mp hdiff).2, norm_nonneg (V₀ x),
      mul_le_mul_of_nonneg_right hη₁ (norm_nonneg (V₀ x))]
  have hsq : |‖V x‖ ^ 2 - ‖V₀ x‖ ^ 2| ≤ η * ‖V₀ x‖ ^ 2 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [href x] at hsq
  obtain ⟨hl, hu⟩ := abs_le.mp hsq
  constructor <;> linarith only [hl, hu]

/-- A sufficient total error budget for the padded cap and column
operators. The reference Gram identity is in quadratic-form notation. -/
theorem columnSweep_gram_sandwich (A B : ∀ i, E i →L[𝕜] E (i + 1)) (b d : ℕ → ℝ)
    (n : ℕ) {η z : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : 1 / 2 ≤ z)
    (href : ∀ x, ‖columnSweep B n x‖ ^ 2 = z * ‖x‖ ^ 2)
    (hb : ∀ i < n, 1 ≤ b i) (hB : ∀ i < n, ‖B i‖ ≤ b i)
    (hd : ∀ i < n, ‖A i - B i‖ ≤ d i) (hp : ∏ i ∈ range n, b i ≤ 4)
    (hs : ∑ i ∈ range n, d i ≤ η / 96) (x : E 0) :
    (1 - η) * z * ‖x‖ ^ 2 ≤ ‖columnSweep A n x‖ ^ 2 ∧
    ‖columnSweep A n x‖ ^ 2 ≤ (1 + η) * z * ‖x‖ ^ 2 := by
  refine gram_sandwich_of_opNorm_sub_le _ _ hη hη₁ hz href ?_ x
  calc
    _ ≤ 4 * (η / 96) * Real.exp (η / 96) :=
      (columnSweep_perturbation A B b d n hb hB hd hp hs).2
    _ ≤ 4 * (η / 96) * 3 := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by linarith only [hη₁] : η / 96 ≤ 1)).trans
        Real.exp_one_lt_three.le) (by positivity)
    _ = η / 8 := by ring

/-- With `m ≤ n` padded factors (including the two caps), the endpoint
columns each cost at most `K * γ` and all other columns together cost
at most `K * γ`. Thus `γ ≤ η / (288 * K)` suffices uniformly in the width.
The reference column norms, the local Lipschitz estimates and the
reference Gram identity are the inputs from the tube construction. -/
theorem tubeSweep_gram_sandwich (A B : ∀ i, E i →L[𝕜] E (i + 1)) (endpoints : Finset ℕ)
    {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) (he : endpoints.card ≤ 2)
    {η z γ K : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : 1 / 2 ≤ z)
    (hK : 0 < K) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ η / (288 * K))
    (href : ∀ x, ‖columnSweep B m x‖ ^ 2 = z * ‖x‖ ^ 2)
    (hB : ∀ i < m, ‖B i‖ ≤ if i ∈ endpoints then 2 else 1)
    (hd : ∀ i < m, ‖A i - B i‖ ≤ K * (if i ∈ endpoints then γ else γ / n))
    (x : E 0) :
    (1 - η) * z * ‖x‖ ^ 2 ≤ ‖columnSweep A m x‖ ^ 2 ∧
    ‖columnSweep A m x‖ ^ 2 ≤ (1 + η) * z * ‖x‖ ^ 2 := by
  have hcard : ((range m).filter (· ∈ endpoints)).card ≤ 2 :=
    (card_le_card (fun _ hi ↦ (mem_filter.mp hi).2)).trans he
  refine columnSweep_gram_sandwich A B (fun i ↦ if i ∈ endpoints then 2 else 1)
    (fun i ↦ K * (if i ∈ endpoints then γ else γ / n)) m hη hη₁ hz href ?_ hB hd ?_ ?_ x
  · intro i _
    split <;> norm_num
  · rw [← prod_filter, prod_const]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard).trans_eq (by norm_num)
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ∑ i ∈ range m, ((if i ∈ endpoints then K * γ else 0) + K * γ / n) := by
        refine sum_le_sum fun i _ ↦ ?_
        split
        · exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add, mul_div_assoc]
      _ = ((range m).filter (· ∈ endpoints)).card * (K * γ) + m * (K * γ / n) := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
          nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 2 * (K * γ) + n * (K * γ / n) := add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
      _ = 3 * (K * γ) := by rw [mul_div_cancel₀ _ hn'.ne']; ring
      _ ≤ η / 96 := by linarith only [(le_div_iff₀ (by positivity : 0 < 288 * K)).mp hγ₁]

end

end PEPSProofs.SignedLocalProduct

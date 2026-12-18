import PEPSProofs.SignedLocalProductAccuracy
import PEPSProofs.SignedLocalProductAtom
import PEPSProofs.SignedLocalProductHamming
import PEPSProofs.SignedLocalProductResampling

/-! Anti-concentration for two distinct permutations in the proof of
`thm:signedlocalproducts`. The bounds are uniform over the local factors. -/

namespace PEPSProofs.SignedLocalProduct

open Equiv Finset
open scoped BigOperators Nat

/-- A single constant absorbs the determinant threshold at every minor size. -/
theorem minorThreshold_bound (ε : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 1 ≤ q →
      (1 + |minorThreshold q ε|) * 2 ≤ D * (1 + (q : ℝ) * Real.log q) := by
  let b := Real.log (((1 + ε) * Real.exp 1) / ((1 - ε) * Real.exp (-1)))
  refine ⟨(1 + |tubeSlope⁻¹| * (1 + |b|)) * 2, by positivity, ?_⟩
  intro q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := mul_nonneg hq'.le (Real.log_natCast_nonneg q)
  have hqlog : (q : ℝ) ≤ 1 + q * Real.log q := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq') hq'.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hq'.ne'] at h
    linarith
  have hf : |Real.log (q ! : ℝ)| ≤ q * Real.log q := by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    have hpow : (q ! : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
    exact (Real.log_le_log (by positivity) hpow).trans_eq (Real.log_pow _ _)
  have hsum : |Real.log (q ! : ℝ) + q * b| ≤ (1 + |b|) * (1 + q * Real.log q) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hq']
    linarith only [hf, mul_le_mul_of_nonneg_right hqlog (abs_nonneg b)]
  unfold minorThreshold
  rw [abs_mul]
  change (1 + |tubeSlope⁻¹| * |Real.log (q ! : ℝ) + q * b|) * 2 ≤ _
  linarith only [hl, mul_le_mul_of_nonneg_left hsum (abs_nonneg tubeSlope⁻¹)]

variable {t q : ℕ}

local notation "Signs" => Fin t → Bool

/-- The row can see only the Hamming distance of the two selected columns.
When the columns coincide the bound still holds. -/
theorem shifted_difference_le (y z : Signs) (c B : ℝ) :
    (𝔼 w : Signs, if |c + (signInner w y - signInner w z)| ≤ B then (1 : ℝ) else 0) ≤
      (1 + |B|) * (1 / Real.sqrt (((univ.filter fun i ↦ y i ≠ z i).card : ℝ) + 1)) := by
  refine le_trans (b := 𝔼 w : Signs,
    if |c + (signInner w y - signInner w z)| ≤ |B| then (1 : ℝ) else 0) ?_ ?_
  · refine expect_le_expect fun w _ ↦ ?_
    split
    · rename_i h
      rw [ite_eq_left (h.trans (le_abs_self B))]
    · split <;> norm_num
  · refine (expect_difference y z (fun a ↦ if |c + a| ≤ |B| then (1 : ℝ) else 0)).trans_le ?_
    simpa only [Fintype.card_subtype] using
      fair_sign_interval_bound {i // y i ≠ z i} c |B| (abs_nonneg _)

/-- Select a row where the permutations differ. First average over that
row, then over one of its two distinct column positions. -/
theorem closePair_le (ε : ℝ) (ht : 1 ≤ t) (π σ : Perm (Fin q)) (hne : π ≠ σ) :
    (𝔼 y : Fin q → (Signs), 𝔼 x : Fin q → (Signs), closePair ε π σ x y) ≤
      (1 + |minorThreshold q ε|) * 2 / Real.sqrt t := by
  obtain ⟨i, hi⟩ : ∃ i, π i ≠ σ i := by
    by_contra! h
    exact hne (Equiv.ext h)
  let B := minorThreshold q ε
  let cost (u v : Signs) :=
    (1 + |B|) * (1 / Real.sqrt (((univ.filter fun j ↦ u j ≠ v j).card : ℝ) + 1))
  refine le_trans (b := 𝔼 y : Fin q → (Signs), cost (y (π i)) (y (σ i))) ?_ ?_
  · refine expect_le_expect fun y _ ↦ ?_
    simp only [closePair, and_iff_right hne]
    exact resample_difference_le i signInner (fun j ↦ y (π j)) (fun j ↦ y (σ j))
      (fun d ↦ if |d| ≤ B then 1 else 0) _ (fun c ↦ shifted_difference_le _ _ c B)
  · refine resample_columns_le hi cost _ fun u ↦ ?_
    unfold cost
    rw [← mul_expect, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (expect_inv_sqrt_hamming_le ht u) (by positivity)

end PEPSProofs.SignedLocalProduct

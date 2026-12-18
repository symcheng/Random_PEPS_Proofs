import PEPSProofs.GraphPartial

/-! The telescoping identity and exterior dependence in `ext:lem:tiltlocal`.
The numerator and denominator can use different physical rows of the same tensor. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private theorem prefix_ratio_prod (F : ℕ → ℝ) (n : ℕ) (hF : ∀ i ≤ n, F i ≠ 0) :
    (∏ i ∈ Finset.range n, F (i + 1) / F i) = F n / F 0 := by
  apply Finset.prod_range_induction _ _ (div_self (hF 0 (Nat.zero_le _))) n
  intro i hi
  field_simp [hF i hi.le, hF 0 (Nat.zero_le _)]

/-- For any ordering from the exterior set to the full active set, the full
contraction quotient factors into the exterior quotient and the successive
quotients of insertion ratios. -/
theorem bornTilt_factor_prefix {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}
    (A B : SiteRows G D p) (P : ℕ → Finset V) (n : ℕ)
    (hA : ∀ i ≤ n, partialContraction A (P i) ≠ 0)
    (hB : ∀ i ≤ n, partialContraction B (P i) ≠ 0) :
    partialContraction B (P n) / partialContraction A (P n) =
      partialContraction B (P 0) / partialContraction A (P 0) *
        ∏ i ∈ Finset.range n,
          (partialContraction B (P (i + 1)) / partialContraction B (P i)) /
            (partialContraction A (P (i + 1)) / partialContraction A (P i)) := by
  rw [Finset.prod_div_distrib, prefix_ratio_prod _ _ hA, prefix_ratio_prod _ _ hB]
  field_simp [hA 0 (Nat.zero_le _), hB 0 (Nat.zero_le _), hA n le_rfl]

/-- Rows at inactive sites do not enter a partial contraction. -/
theorem partialContraction_eq_of_rows_on {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}
    (A B : SiteRows G D p) (U : Finset V) (h : ∀ v ∈ U, A v = B v) :
    partialContraction A U = partialContraction B U := by
  have hOperators : activityOperators A U = activityOperators B U := by
    funext v
    by_cases hv : v ∈ U
    · simp [activityOperators, activeGram, hv, h v hv]
    · simp [activityOperators, hv]
  simp [partialContraction, hOperators]

end PEPSProofs.ReadoutBorn

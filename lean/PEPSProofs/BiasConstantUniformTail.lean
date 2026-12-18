import PEPSProofs.ReadoutSupportTail

/-! The finite-torus summation step from `bias:eq:contourcriterion` and
`fd:eq:supporttail`, with the fixed cut factor included in the base. -/

namespace PEPSProofs.BiasConstant

open PEPSProofs.ReadoutBorn

/-- The area cutoff leaves only finitely many nonempty tails below the
large-torus threshold. Bound those tails after dividing by the target rate. -/
theorem uniform_tail {base H ρ : ℝ} (hb : 0 < base) (hρ : base < ρ)
    (hρ₁ : ρ < 1) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ L R : ℕ, 0 < L →
      (∑ n ∈ Finset.Icc R (L * L), contourPrefactor n * (base * H ^ ((L : ℝ)⁻¹)) ^ n) ≤
        C * ρ ^ R := by
  obtain ⟨L₀, C, hC, hlarge⟩ := contourSupportTail hb hρ hρ₁ hH
  have hρ₀ : 0 < ρ := hb.trans hρ
  let ratio (p : ℕ × ℕ) :=
    (∑ n ∈ Finset.Icc p.2 (p.1 * p.1),
      contourPrefactor n * (base * H ^ ((p.1 : ℝ)⁻¹)) ^ n) / ρ ^ p.2
  have hfin := (Set.finite_Iio L₀).prod (Set.finite_Iic (L₀ * L₀))
  obtain ⟨D, hD⟩ := (hfin.image ratio).bddAbove
  have hpos : 0 < max C D := hC.trans_le (le_max_left _ _)
  refine ⟨max C D, hpos, ?_⟩
  intro L R _
  rcases le_or_gt L₀ L with hL | hL
  · exact (hlarge L R _ hL fun _ hn ↦ (Finset.mem_Icc.mp hn).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ₀.le R))
  rcases le_or_gt R (L * L) with hR | hR
  · have hbound : ratio (L, R) ≤ D :=
      hD ⟨(L, R), ⟨hL, hR.trans (Nat.mul_le_mul hL.le hL.le)⟩, rfl⟩
    exact (div_le_iff₀ (pow_pos hρ₀ R)).mp (hbound.trans (le_max_right _ _))
  · rw [Finset.Icc_eq_empty_of_lt hR, Finset.sum_empty]
    exact mul_nonneg hpos.le (pow_nonneg hρ₀.le R)

end PEPSProofs.BiasConstant

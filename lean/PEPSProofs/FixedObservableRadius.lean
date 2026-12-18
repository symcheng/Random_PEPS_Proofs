import PEPSProofs.ProjectedLogReadout
import PEPSProofs.PrefixRadius

/-! The relative probability budget for fixed-support cut readouts. -/

open MeasureTheory

namespace PEPSProofs

/-- The same integer choice used for prefix estimates also budgets a single
exponentially decaying sum of mean log errors. -/
theorem fixedSupportRadius_budget {N : ℕ} (hN : 0 < N) {K β ε η : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η) :
    let r := prefixRadius N K (2 * β) ε η
    (N : ℝ) * K * Real.exp (-β * (r : ℝ)) ≤ η * Real.log (1 + ε) := by
  let r := prefixRadius N K (2 * β) ε η
  let C := 4 + 8 / (Real.exp 1 * (2 * β))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : 1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ 8 / (Real.exp 1 * (2 * β)) by positivity]
  have hA := mul_pos (mul_pos hN' hK) (zero_lt_one.trans_le hC)
  have hB : 0 < η * Real.log (1 + ε) := mul_pos hη (Real.log_pos (by linarith))
  have hrad := prefixRadius_ge_threshold N K (2 * β) ε η
  have h := cavity_radius_budget hA hB (show 0 < 2 * β by positivity) hrad
  change (N : ℝ) * K * Real.exp (-β * r) ≤ _
  have hscale : -β * (r : ℝ) = -(2 * β) * r / 2 := by ring
  rw [hscale]
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg hN'.le hK.le) hC) (Real.exp_nonneg _)).trans h

theorem fixedSupportRatio_at_radius {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (a b : Ω → ℝ) (a' b' : ℕ → Ω → ℝ)
    {K β ε η : ℝ} (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η)
    (hA : Measurable a) (hB : Measurable b)
    (hA' : ∀ r, Measurable (a' r)) (hB' : ∀ r, Measurable (b' r))
    (hPos : ∀ r, ∀ᵐ x ∂μ, 0 < a x ∧ 0 < b x ∧ 0 < a' r x ∧ 0 < b' r x)
    (hIntA : ∀ r, Integrable (fun x ↦ |Real.log (a' r x) - Real.log (a x)|) μ)
    (hIntB : ∀ r, Integrable (fun x ↦ |Real.log (b' r x) - Real.log (b x)|) μ)
    (hMean : ∀ r : ℕ, (∫ x, |Real.log (a' r x) - Real.log (a x)| ∂μ) +
      (∫ x, |Real.log (b' r x) - Real.log (b x)| ∂μ) ≤ (N : ℝ) * K * Real.exp (-β * r)) :
    let r := prefixRadius N K (2 * β) ε η
    μ.real {x | |a' r x / b' r x - a x / b x| > ε * (a x / b x)} ≤ η := by
  let r := prefixRadius N K (2 * β) ε η
  exact normalized_readout_ratio_probability a b (a' r) (b' r) hε (hPos r)
    hA hB (hA' r) (hB' r) (hIntA r) (hIntB r) ((hMean r).trans (fixedSupportRadius_budget hN hK hβ hε hη))

end PEPSProofs

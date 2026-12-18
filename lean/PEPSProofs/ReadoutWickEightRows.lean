import PEPSProofs.ReadoutWickEightFields

/-! One- and two-predecessor rows of the weighted eight-copy model. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- All predecessor spins coincide in the row checked by the finite certificate. -/
def wickEightGaugeRow (d : ℝ) (f : WickEightSpin → ℝ) (i : ℕ) (parent : WickEightSpin) : ℝ :=
  ∑ τ ∈ wickEightSpinStates, wickEightExtractedWeight τ * f τ ^ (4 - i) *
    wickSpinEdgeWeight d parent τ ^ i

/-- It suffices to verify the row at the smallest bond dimension. -/
theorem wickEightGaugeRow_antitone {d d' : ℝ} (hd : 0 < d) (hdd' : d ≤ d')
    (f : WickEightSpin → ℝ) (hf : ∀ σ ∈ wickEightSpinStates, 0 ≤ f σ) (i : ℕ) (parent : WickEightSpin) :
    wickEightGaugeRow d' f i parent ≤ wickEightGaugeRow d f i parent := by
  have hd' : 0 < d' := hd.trans_le hdd'
  unfold wickEightGaugeRow
  refine Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ ?_
  · unfold wickSpinEdgeWeight
    apply pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr hd'.le) _)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hd'.le) ((inv_le_inv₀ hd' hd).mpr hdd') _
  · exact mul_nonneg (by unfold wickEightExtractedWeight; positivity) (pow_nonneg (hf τ hτ) _)

/-- Cauchy–Schwarz gives a two-predecessor bound for different fixed parent
spins from the two corresponding equal-parent rows. -/
theorem wickEightTwoPredecessorRow_le {d c : ℝ} (hc : 0 ≤ c)
    (f : WickEightSpin → ℝ) (hf : ∀ σ ∈ wickEightSpinStates, 0 ≤ f σ)
    {s t : WickEightSpin} (hs : s ∈ wickEightSpinStates) (ht : t ∈ wickEightSpinStates)
    (hrow : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 2 a ≤ c * f a ^ 2) :
    (∑ τ ∈ wickEightSpinStates, wickEightExtractedWeight τ * f τ ^ 2 *
        wickSpinEdgeWeight d s τ * wickSpinEdgeWeight d t τ) ≤ c * f s * f t := by
  let u (a τ : WickEightSpin) := Real.sqrt (wickEightExtractedWeight τ) * f τ * wickSpinEdgeWeight d a τ
  have hA (τ : WickEightSpin) : 0 ≤ wickEightExtractedWeight τ := by unfold wickEightExtractedWeight; positivity
  have hab (τ : WickEightSpin) : wickEightExtractedWeight τ * f τ ^ 2 *
      wickSpinEdgeWeight d s τ * wickSpinEdgeWeight d t τ = u s τ * u t τ := by
    unfold u
    nth_rewrite 1 [← Real.sq_sqrt (hA τ)]
    ring
  have hsq (a τ : WickEightSpin) :
      u a τ ^ 2 = wickEightExtractedWeight τ * f τ ^ 2 * wickSpinEdgeWeight d a τ ^ 2 := by
    simp only [u, mul_pow, Real.sq_sqrt (hA τ)]
  calc
    _ = ∑ τ ∈ wickEightSpinStates, u s τ * u t τ := Finset.sum_congr rfl fun τ _ ↦ hab τ
    _ ≤ Real.sqrt (wickEightGaugeRow d f 2 s) * Real.sqrt (wickEightGaugeRow d f 2 t) := by
      simpa only [hsq, wickEightGaugeRow] using
        Real.sum_mul_le_sqrt_mul_sqrt wickEightSpinStates (u s) (u t)
    _ ≤ Real.sqrt (c * f s ^ 2) * Real.sqrt (c * f t ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt (hrow s hs)) (Real.sqrt_le_sqrt (hrow t ht))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_sq (hf s hs), Real.sqrt_sq (hf t ht)]
      calc
        _ = (Real.sqrt c * Real.sqrt c) * f s * f t := by ring
        _ = _ := by rw [Real.mul_self_sqrt hc]

/-- A one- or two-predecessor step pays its row cap and returns one gauge
factor for each assigned predecessor. -/
theorem wickEightPredecessorSum_le {A : Type*} [DecidableEq A] (P : Finset A) {d c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (f : WickEightSpin → ℝ) (hf : ∀ σ ∈ wickEightSpinStates, 0 ≤ f σ)
    (h₁ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 1 a ≤ c₁ * f a)
    (h₂ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 2 a ≤ c₂ * f a ^ 2)
    (σ : A → WickEightSpin) (hσ : ∀ x ∈ P, σ x ∈ wickEightSpinStates)
    (hpos : 0 < P.card) (hle : P.card ≤ 2) :
    (∑ τ ∈ wickEightSpinStates, wickEightExtractedWeight τ * f τ ^ (4 - P.card) *
      ∏ x ∈ P, wickSpinEdgeWeight d (σ x) τ) ≤ (if P.card = 1 then c₁ else c₂) * ∏ x ∈ P, f (σ x) := by
  by_cases hone : P.card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
    have hmem := hσ x (by simp [hx])
    rw [ite_eq_left hone, hone, hx]
    simpa [wickEightGaugeRow] using h₁ (σ x) hmem
  · have htwo : P.card = 2 := by omega
    obtain ⟨x, y, hxy, hP⟩ := Finset.card_eq_two.mp htwo
    have hx := hσ x (by simp [hP])
    have hy := hσ y (by simp [hP])
    rw [ite_eq_right hone, htwo, hP]
    simpa [Finset.prod_pair hxy, mul_assoc] using wickEightTwoPredecessorRow_le hc₂ f hf hx hy h₂

/-- A certificate can charge the residual weight of a crossing bond to the
occupied endpoint's gauge after extracting the two inverse factors. -/
theorem wickEightBoundaryWeight_le_gauge {d z : ℝ} {σ : WickEightSpin}
    (hσ : σ ∈ wickEightSpinStates) (hz : d⁻¹ ^ (wickSpinLength σ - 2) ≤ z) :
    wickSpinEdgeWeight d σ 1 ≤ (d⁻¹) ^ 2 * z := by
  have hlen := wickEightSpinLength_two_le_of_mem hσ
  rw [wickSpinEdgeWeight, wickSpinDistance_comm_of_perms σ 1, wickSpinDistance, inv_one, one_mul]
  rw [show wickSpinLength σ = 2 + (wickSpinLength σ - 2) by omega, pow_add]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

end PEPSProofs.ReadoutBorn

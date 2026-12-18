import PEPSProofs.AmplitudeFinitePowersReducedEnergy
import PEPSProofs.AmplitudeFinitePowersSextic

/-! All finite-power conclusions through order five, and the exponential estimate through order six. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

def volumeSix := 2 * stepCost 1 ^ 2 + sixthCost

def fixedSix := 1010 + 2 * volumeSix

theorem volumeSix_pos : 0 < volumeSix := by
  unfold volumeSix stepCost sixthCost
  positivity

theorem cost_six (n : ℕ) {D : ℕ} (hD : 0 < D) :
    2 * escapeCost n D + directionCost n D ≤ fixedSix + volumeSix * n / (D : ℝ) ^ 6 := by
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD)
  have h6 := pow_le_one₀ (by positivity : 0 ≤ (D : ℝ)⁻¹) hq (n := 6)
  have h8 : (D : ℝ)⁻¹ ^ 8 ≤ (D : ℝ)⁻¹ ^ 6 :=
    pow_le_pow_of_le_one (by positivity) hq (by decide)
  have hp : 0 ≤ sixthCost := by unfold sixthCost; positivity
  unfold escapeCost directionCost fixedSix volumeSix
  rw [div_eq_mul_inv, ← inv_pow]
  have h := mul_le_mul_of_nonneg_left h8
    (by positivity : 0 ≤ ((n : ℝ) + 1) * stepCost 1 ^ 2)
  linarith only [h, mul_le_of_le_one_right (sq_nonneg (stepCost 1)) h6,
    mul_le_of_le_one_right hp h6, sq_nonneg (stepCost 1)]

variable {L D h : ℕ} [NeZero L] [Fact (1 < L)]

theorem Domain.exponential_six (t : Domain L) (hD : 576 ≤ D) (hh : h ≤ 6) :
    let b := Real.exp (-fixedSix) * Real.exp (-volumeSix * t.size / (D : ℝ) ^ h)
    b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  intro b
  have hd : 0 < D := by omega
  have : NeZero D := ⟨hd.ne'⟩
  have hp : b ≤ (∫ x, 1 - t.P D x ∂law L D) := by
    refine le_trans ?_ (t.unit_lower (by omega) (t.direction_fourth hD))
    unfold b
    rw [← Real.exp_add, neg_mul, neg_div, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
    refine (cost_six t.size hd).trans ?_
    have hc := volumeSix_pos
    have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
    gcongr
  refine ⟨hp, hp.trans ?_⟩
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  have ht := t.estimate hd.ne'
  refine integral_mono_ae ((integrable_const _).sub hi) ht.integrable ?_
  filter_upwards [hr, ht.lower] with x hx hg
  nlinarith [Real.sq_sqrt hx.1, sq_nonneg (1 - Real.sqrt (t.P D x))]

theorem exponential_through_six (hh : h ≤ 6) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℕ, 576 ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  exact ⟨Real.exp (-fixedSix), volumeSix, Real.exp_pos _, volumeSix_pos,
    fun _ hD _ _ _ t ↦ t.exponential_six hD hh⟩

/-- All conclusions of amp:thm:finitepowers at the first five positive orders.
The full manuscript quantifies over every positive integer. -/
theorem finite_powers_through_five (h : ℕ) (hh : h ∈ Set.Icc 1 5) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℕ, 576 ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D) ∧
    (∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ D ^ h →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ D ^ h →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  have h6 : h < 6 := Nat.lt_of_le_of_lt hh.2 (by decide)
  refine ⟨exponential_through_six h6.le, subsextic_positive h6, ?_⟩
  intro ε hε
  simpa only [one_mul] using (subsextic_powers 1 h6).limits hε

end PEPSProofs.AmplitudeFinitePowers

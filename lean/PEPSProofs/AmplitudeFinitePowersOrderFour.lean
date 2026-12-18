import PEPSProofs.AmplitudeFinitePowersFourth
import PEPSProofs.AmplitudeFinitePowersQuartic

/-! The exponential estimate through order four and the complete finite-power statement through order three. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

/-- The constants are deliberately coarse. Neither depends on the volume or separation. -/
def volumeCost := 2 * stepCost 1 + spinCost 4

def baseCost := 1152 + 2 * stepCost 1

theorem volumeCost_pos : 0 < volumeCost := by
  unfold volumeCost stepCost spinCost
  positivity

theorem cost_four (n : ℕ) {D : ℕ} (hD : 0 < D) :
    2 * magnetCost n D + fourthCost n D ≤ baseCost + volumeCost * n / (D : ℝ) ^ 4 := by
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD)
  have hd := pow_le_one₀ (by positivity : 0 ≤ (D : ℝ)⁻¹) hq (n := 4)
  have hs : stepCost (D : ℝ)⁻¹ = stepCost 1 * (D : ℝ)⁻¹ ^ 4 := by simp [stepCost]
  have hp : 0 ≤ stepCost 1 := by unfold stepCost; positivity
  have hb := mul_le_of_le_one_right hp hd
  unfold magnetCost fourthCost baseCost volumeCost
  rw [hs, div_eq_mul_inv, ← inv_pow]
  linarith only [hb]

variable {L D h : ℕ} [NeZero L] [Fact (1 < L)]

theorem Domain.exponential (t : Domain L) (hD : 576 ≤ D) (hh : h ≤ 4) :
    let b := Real.exp (-baseCost) * Real.exp (-volumeCost * t.size / (D : ℝ) ^ h)
    b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  intro b
  have hd : 0 < D := by omega
  have : NeZero D := ⟨hd.ne'⟩
  have hp : b ≤ (∫ x, 1 - t.P D x ∂law L D) := by
    refine le_trans ?_ (t.original_lower hD)
    unfold b
    rw [← Real.exp_add, neg_mul, neg_div, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
    refine (cost_four t.size hd).trans ?_
    have hc := volumeCost_pos
    have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
    gcongr
  refine ⟨hp, hp.trans ?_⟩
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  have ht := t.estimate hd.ne'
  refine integral_mono_ae ((integrable_const _).sub hi) ht.integrable ?_
  filter_upwards [hr, ht.lower] with x hx hg
  nlinarith [Real.sq_sqrt hx.1, sq_nonneg (1 - Real.sqrt (t.P D x))]

theorem exponential_through_four (hh : h ≤ 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℕ, 576 ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  exact ⟨Real.exp (-baseCost), volumeCost, Real.exp_pos _, volumeCost_pos,
    fun _ hD _ _ _ t ↦ t.exponential hD hh⟩

/-- All conclusions of amp:thm:finitepowers at the first three positive orders.
The full manuscript quantifies over every positive integer. -/
theorem finite_powers_through_three (h : ℕ) (hh : h ∈ Set.Icc 1 3) :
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
  have h4 : h < 4 := Nat.lt_succ_of_le hh.2
  refine ⟨exponential_through_four h4.le, subquartic_positive h4, ?_⟩
  intro ε hε
  simpa only [one_mul] using (subquartic_powers 1 h4).limits hε

end PEPSProofs.AmplitudeFinitePowers

import PEPSProofs.AmplitudeFinitePowersUnitMoment

/-! Transfer the short-path weighted bound to the contraction of unit directions. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn Domain

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem unit_energy [Fact (2 < L)] (U : Finset TV) :
    energy TG D U.powerset =
      singletonFactor D ^ U.card * ∫ x, unitZ U x ^ 2 ∂law L D := by
  rw [← (partition_energy _).2, unit_moment U 2]
  congr 1
  simp [gaussianGraphSiteLaw, rowScale_square, SiteIndex, TNLean.PEPS.card_torusIncidentEdge,
    singletonFactor, inv_pow]

theorem Domain.unit_switched (t : Domain L) (hd : 2 ≤ D) :
    (∫ x, unitZ t.active x ^ 2 * t.P D x ∂law L D) ≤
      (1 - Real.exp (-escapeCost t.size D)) * ∫ x, unitZ t.active x ^ 2 ∂law L D := by
  have : Fact (2 < L) := ⟨t.side⟩
  have hm := t.relative_magnet hd
  rw [magnet_energy t.root_inactive, unit_energy, ← (eq_div_iff
    (pow_ne_zero _ (singletonFactor_pos D).ne')).mp (rescaled_square (D := D) t.root_inactive),
    unit_switch t.root_inactive] at hm
  have he : (∫ x, unitZ t.active x ^ 2 * t.P D x ∂law L D) =
      ∫ x, unitZ t.active x ^ 2 * cavityP t.active t.root x ∂law L D := by
    apply integral_congr_ae
    filter_upwards [t.cavity (D := D)] with x hx
    rw [hx]
  rw [he]
  apply le_of_mul_le_mul_right _ (pow_pos (singletonFactor_pos D) t.active.card)
  unfold law
  linarith only [hm]

theorem Domain.unit_moments (t : Domain L) (hd : 2 ≤ D) {b : ℝ} (hb : 0 ≤ b)
    (hf : (∫ x, unitZ t.active x ^ 4 ∂law L D) ≤ Real.exp b) :
    CorrectedMoments (law L D) (t.P D) (unitZ t.active) b (1 - Real.exp (-escapeCost t.size D)) := by
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  exact ⟨hi, hr, unit_integrable _ _, unit_integrable _ _,
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)).trans (unit_square_lower _), hf, t.unit_switched hd⟩

theorem Domain.unit_product (t : Domain L) (hd : 2 ≤ D) :
    Real.exp (-(2 * escapeCost t.size D)) ≤
      (∫ x, 1 - t.P D x ∂law L D) * ∫ x, unitZ t.active x ^ 4 ∂law L D := by
  let b := ∫ x, unitZ t.active x ^ 4 ∂law L D
  have hb : 0 ≤ b := integral_nonneg (fun _ ↦ by positivity)
  have hm := t.unit_moments hd hb (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp b))
  refine le_trans ?_ hm.cauchy
  rw [neg_mul_eq_neg_mul, show -(2 : ℝ) * escapeCost t.size D = (2 : ℕ) * (-escapeCost t.size D) by
    push_cast; ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
  have hu := mul_le_mul_of_nonneg_left (unit_square_lower (G := TG) (D := D) t.active)
    (Real.exp_pos (-escapeCost t.size D)).le
  unfold law at *
  linarith only [hu, hm.switched]

theorem Domain.unit_lower (t : Domain L) (hd : 2 ≤ D) {b : ℝ}
    (hf : (∫ x, unitZ t.active x ^ 4 ∂law L D) ≤ Real.exp b) :
    Real.exp (-(2 * escapeCost t.size D + b)) ≤ ∫ x, 1 - t.P D x ∂law L D := by
  have hi : 0 ≤ (∫ x, 1 - t.P D x ∂law L D) :=
    integral_nonneg_of_ae ((t.purity (D := D)).2.mono fun _ hx ↦ sub_nonneg.mpr hx.2)
  apply le_of_mul_le_mul_right _ (Real.exp_pos b)
  rw [← Real.exp_add, neg_add, add_assoc, neg_add_cancel, add_zero]
  exact (t.unit_product hd).trans (mul_le_mul_of_nonneg_left hf hi)

end PEPSProofs.AmplitudeFinitePowers

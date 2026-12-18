import PEPSProofs.AmplitudeFinitePowersSubquadratic
import PEPSProofs.AmplitudeFinitePowersGap

/-! Unconditional limits on subquadratic volumes and positive lower bounds at order one. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

theorem PurityMajorant.signed_uniform {m : ℕ → ℕ} (hm : PurityMajorant m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (r : ℕ),
      1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ m D →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε := by
  have ht : Tendsto (fun D ↦ logFactor * hm.err D ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have hc := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0), mul_zero]
      using ((hc.tendsto 0).comp hm.vanish).const_mul logFactor
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with D hd hD
  have : NeZero D := ⟨hD.ne'⟩
  intro L _ _ r hr hfit hn
  let t : Domain L := .last r hr hfit
  have hp := (t.purity (D := D)).2.mono fun _ hx ↦ hx.1
  refine (signed_gap_bound hD.ne' r).trans_lt (lt_of_le_of_lt ?_ hd)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg_of_ae hp) (hm.bound L D t hn) (by norm_num)) logFactor_pos.le

/-- For N ≤ D^h and r² ≤ D^h respectively, all three constant lower bounds
hold simultaneously and uniformly over the allowed sites and sizes. -/
theorem PurityMajorant.positive {h : ℕ} (hm : PurityMajorant (fun D ↦ 4 * D ^ h)) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r) := by
  filter_upwards [hm.uniform zero_lt_one,
    hm.signed_uniform (by norm_num : (0 : ℝ) < 1 / 4)] with D ht hs
  intro L _ _
  constructor
  · intro v w hL hne hsep hn
    have hb := ht L (.holes v w hL hne hsep) (by simp only [size]; omega)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, error] using hb.2.1
  · intro r hr hfit hn
    have hd := diamond_volume hr hn
    have hb := ht L (.last r hr hfit) hd
    refine ⟨?_, ?_⟩
    · simpa only [show (2 : ℝ) - 1 = 1 by norm_num, error] using hb.2.1
    · have hu := (abs_lt.mp (hs L r hr hfit hd)).1
      linarith only [hu, Real.one_half_lt_eulerMascheroniConstant]

theorem Subquadratic.signed_uniform {m : ℕ → ℕ} (hm : Subquadratic m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (r : ℕ),
      1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ m D →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε := by
  exact hm.majorant.signed_uniform hε

/-- For N ≤ D and r² ≤ D respectively, all three constant lower bounds
hold simultaneously and uniformly over the allowed sites and sizes. -/
theorem linear_positive :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r) := by
  have hm : PurityMajorant (fun D ↦ 4 * D ^ 1) := by
    simpa only [pow_one] using (linear_volume 4).majorant
  simpa only [pow_one] using hm.positive

end PEPSProofs.AmplitudeFinitePowers

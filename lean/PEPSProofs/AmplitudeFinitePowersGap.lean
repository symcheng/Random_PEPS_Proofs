import PEPSProofs.AmplitudeFinitePowersInsertion
import PEPSProofs.AmplitudeFinitePowersReduction

/-! The signed final-prefix insertion has a dimension-free error bound in terms of mean purity. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

variable {L D h : ℕ} [NeZero L] [Fact (1 < L)]

/-- Signed gap in the order of Eq. `amp:eq:lastprobe`, with both ratios on the same sample. -/
def signedGap (L D r : ℕ) [NeZero L] [Fact (1 < L)] : ℝ :=
  ∫ x, logInsertion (localRowMajorPrefix (lastIndex L) r) (lastSite L) x -
    logInsertion (rowMajorPrefix L (lastIndex L)) (lastSite L) x ∂law L D

/-- This estimate uses the original law, without moment or replica hypotheses. -/
theorem signed_gap_bound (hD : D ≠ 0) (r : ℕ) :
    |signedGap L D r - Real.eulerMascheroniConstant| ≤
      logFactor * (∫ x, lastPurity r x ∂law L D) ^ (1 / 8 : ℝ) := by
  have hv := root_not_mem_rowMajorPrefix L (lastIndex L)
  have hs := root_not_mem_localRowMajorPrefix (lastIndex L) r
  have hu : ∀ u : TorusVertex L L, u ≠ lastSite L → u ∈ rowMajorPrefix L (lastIndex L) := by
    rw [last_prefix]
    exact fun u h ↦ Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  obtain ⟨hi, hb⟩ := log_insertion_bound (G := torusGraph L L) hD hs
  have hf := log_insertion_full (G := torusGraph L L) hD hv hu
  unfold signedGap law lastSite
  rw [integral_sub hi (log_insertion_bound hD hv).1, hf, sub_neg_eq_add, add_sub_cancel_right]
  exact (abs_integral_le_integral_abs).trans hb

theorem ReplicaBounds.signed_uniform (m : ReplicaBounds (h + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (r : ℕ),
      1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ 4 * D ^ h →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε := by
  have hc : ContinuousAt (fun y : ℝ ↦ logFactor * y ^ (1 / 8 : ℝ)) 0 :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8))).continuousAt
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [m.uniform hδ, eventually_gt_atTop (0 : ℕ)] with D hd hD
  intro L _ _ r hr hfit hn
  have hp := (hd L (.last r hr hfit) hn).1
  simp only [P] at hp
  have hb := hbound (x := ∫ x, lastPurity r x ∂law L D)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]; exact hp.2)
  simp only [Real.dist_eq, Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0), mul_zero,
    sub_zero] at hb
  exact (signed_gap_bound hD.ne' r).trans_lt ((le_abs_self _).trans_lt hb)

theorem ReplicaBounds.signed_positive (m : ReplicaBounds (h + 1)) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (r : ℕ),
      1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h → 1 / 4 < signedGap L D r := by
  filter_upwards [m.signed_uniform (by norm_num : (0 : ℝ) < 1 / 4)] with D hd
  intro L _ _ r hr hfit hn
  have hb := (abs_lt.mp (hd L r hr hfit (diamond_volume hr hn))).1
  linarith only [hb, Real.one_half_lt_eulerMascheroniConstant]

end PEPSProofs.AmplitudeFinitePowers

import PEPSProofs.ReadoutContourCountFiniteDCharges
import PEPSProofs.ReadoutContourCountFiniteDPolygonSeries
import PEPSProofs.ReadoutContourCountTorusTail

/-! The geometric tail for the D≥16, q≥1/16 noisy readout row. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- The actual weighted torus supports obey the original D≥16 and
q≥1/16 row's rate using the short radius 63/200 certificate. -/
theorem finiteD_sixteen_weighted_rootedTorusSupportTail {d q H ρ : ℝ}
    (hd : 16 ≤ d) (hq : 1 / 16 ≤ q) (hq' : q ≤ 1 / 2) (hH : 1 ≤ H)
    (hρ₀ : 99858 / 100000 < ρ) (hρ₁ : ρ < 1) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          H ^ ((n : ℝ) / L) * readoutAreaCharge d q ^ n * edgeCharge d ^ supportBoundaryCount (torusGraph L L) S.val ≤
        C * ρ ^ R := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 16)]
  have hc : 0 < cavityCharge d := zero_lt_one.trans_le (one_le_cavityCharge_of_large (by linarith))
  have hc₂ : 0 < cavityCharge (d ^ 2) := zero_lt_one.trans_le (one_le_cavityCharge_of_large hd₂)
  have hp : 0 < purity q := by unfold purity; nlinarith [sq_nonneg (q - 1 / 2)]
  have hs : 0 < spinCharge (d ^ 2) := by unfold spinCharge; positivity
  have hdSpin : 0 < spinCharge d := by unfold spinCharge; positivity
  refine weighted_rootedTorusSupportTail_of_summable (z := 63 / 200)
    (by unfold readoutAreaCharge; positivity) (by unfold edgeCharge; positivity)
    (by norm_num) (by norm_num) finiteD_polygonWeights_summable hH hρ₁ ?_
  exact (finiteD_sixteen_rate_of_polygonBound hd hq hq' finiteD_polygonSeries_le.2).trans hρ₀

/-- Specialization to the seam charge used in the finite-D readout proof. -/
theorem finiteD_sixteen_weighted_rootedTorusSupportTail_manuscript {d q ρ : ℝ}
    (hd : 16 ≤ d) (hq : 1 / 16 ≤ q) (hq' : q ≤ 1 / 2)
    (hρ₀ : 99858 / 100000 < ρ) (hρ₁ : ρ < 1) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          (spinCharge d * cavityCharge d ^ 12) ^ ((n : ℝ) / L) *
            readoutAreaCharge d q ^ n * edgeCharge d ^ supportBoundaryCount (torusGraph L L) S.val ≤
        C * ρ ^ R := by
  have hd₀ : 0 < d := by linarith
  have hSpin : 1 ≤ spinCharge d := by
    unfold spinCharge
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity)) |>.trans
      (le_add_of_nonneg_right (by positivity))
  have hCavity : 1 ≤ cavityCharge d := one_le_cavityCharge_of_large (by linarith)
  exact finiteD_sixteen_weighted_rootedTorusSupportTail hd hq hq'
    (one_le_mul_of_one_le_of_one_le hSpin (one_le_pow₀ hCavity)) hρ₀ hρ₁

end PEPSProofs.ReadoutBorn

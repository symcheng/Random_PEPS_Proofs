import PEPSProofs.ReadoutDeletionSupport
import PEPSProofs.ReadoutDeletionPairCharge

/-! The actual one-support bound with the manuscript's two closed-leg
charges and the separate fixed three-site seed cost. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem seedDeletionFourthRoot (s f g : ℝ≥0∞) :
    (((s * f) ^ (1 / 2 : ℝ)) * g ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      s ^ (1 / 4 : ℝ) * (f * g) ^ (1 / 4 : ℝ) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The common site and one-leg counts of the two native deletion plans
bound the sharp support contribution with `C(D²)` and `C(D)`. -/
theorem sharpExteriorContribution_charge {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (P : SeedGraphPath (G := G)) (n : ℕ) (hn : 4 < n) (h : V → Option (Fin 2)) (B S : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hv' : h v = none)
    (tail : NativeDeletionPlan G (n + 1) ((Finset.univ : Finset V) \ P.sites) (componentExterior G S))
    (ball : NativeDeletionPlan G (n + 1) B (B ∩ componentExterior G S)) (N K : ℕ)
    (htN : tail.siteCount ≤ N) (hbN : ball.siteCount ≤ N)
    (htK : tail.oneLegCount ≤ K) (hbK : ball.oneLegCount ≤ K) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionSharpActivity q h B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw G (n + 1) 2) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw G (n + 1) 2) ≤
      (A ^ (1 / 2 : ℝ) * (nativePathConditionalCost (n + 1)) ^ (1 / 4 : ℝ) *
        ((ENNReal.ofReal (cavityCharge (((n + 1 : ℕ) : ℝ) ^ 2))) ^ N *
          (ENNReal.ofReal (cavityCharge ((n + 1 : ℕ) : ℝ))) ^ K)) *
      ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G (n + 1) 2 := by
  have hBound := sharpExteriorContribution_lintegral_bound hq hq₁ P n h B S v a hv hv' tail ball A hAct
  rw [seedDeletionFourthRoot] at hBound
  have hPair := nativeDeletionPlan_pair_charge tail ball h (by omega) N K htN hbN htK hbK
  refine hBound.trans ?_
  have hSeed : 0 ≤ (nativePathConditionalCost (n + 1)) ^ (1 / 4 : ℝ) := zero_le
  have hActivity : 0 ≤ A ^ (1 / 2 : ℝ) := zero_le
  have hWeight : 0 ≤ ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G (n + 1) 2 := zero_le
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPair hSeed) hActivity) hWeight)

end PEPSProofs.ReadoutBorn

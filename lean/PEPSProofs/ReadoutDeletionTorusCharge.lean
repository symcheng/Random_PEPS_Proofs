import PEPSProofs.ReadoutDeletionNeighborhoodOrder
import PEPSProofs.ReadoutDeletionSupportCharge
import PEPSProofs.ReadoutContourCountWideRate

/-! Use the actual deletion orders of the closed support neighborhood to
bound the support contribution without supplying order witnesses. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
  [LinearOrder (TorusVertex L L)]

/-- The charge exponents for an actual connected support on the torus. -/
theorem torus_sharpExteriorContribution_charge {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (L4 : 4 ≤ L) (d : ℕ) (hd : 4 < d)
    (h : TorusVertex L L → Option (Fin 2)) (B S : Finset (TorusVertex L L))
    (v : TorusVertex L L) (a : Fin 2) (hv : v ∈ S) (hv' : h v = none)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (hSB : ¬ S ⊆ B)
    (A : ℝ≥0∞) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    let W := closedSupportNeighborhood Q S
    let b := supportBoundaryCount Q S
    let k := (supportBoundaryCount Q W : ℝ) / 2 + 2 * (W.card : ℝ) / (L : ℝ)
    (∫⁻ x, deletionSharpActivity q h B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw Q (d + 1) 2) ≤ A →
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw Q (d + 1) 2) ≤
      (A ^ (1 / 2 : ℝ) * (nativePathConditionalCost (d + 1)) ^ (1 / 4 : ℝ) *
        ((ENNReal.ofReal (cavityCharge (((d + 1 : ℕ) : ℝ) ^ 2))) ^ (S.card + b) *
          (ENNReal.ofReal (cavityCharge ((d + 1 : ℕ) : ℝ))) ^ k)) *
      ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw Q (d + 1) 2 := by
  intro Q W b k hAct
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  obtain ⟨P, -, full, mixed, hFullN, hMixN, hFullK, hMixK⟩ :=
    torusReadout_nativeDeletionOrders L4 S B v hv hS hSB (D := d + 1) (by omega)
  let N := S.card + b
  let K := max full.oneLegCount mixed.oneLegCount
  have hN : W.card ≤ N := closedSupportNeighborhood_card_le Q S
  have hCharge := sharpExteriorContribution_charge hq hq₁ P d hd h B S v a hv hv'
    full mixed N K (hFullN.trans ((Nat.sub_le _ _).trans hN)) (hMixN.trans hN)
    (le_max_left _ _) (le_max_right _ _) A hAct
  have hK : (2 * K + 4) * L ≤ supportBoundaryCount Q W * L + 4 * W.card := by
    by_cases hle : full.oneLegCount ≤ mixed.oneLegCount
    · simpa only [K, max_eq_right hle] using hMixK
    · simpa only [K, max_eq_left (le_of_not_ge hle)] using hFullK
  have hKr : (2 * (K : ℝ) + 4) * (L : ℝ) ≤
      (supportBoundaryCount Q W : ℝ) * (L : ℝ) + 4 * (W.card : ℝ) := by
    exact_mod_cast hK
  have hL : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hKk : (K : ℝ) ≤ k := by
    change (K : ℝ) ≤ (supportBoundaryCount Q W : ℝ) / 2 + 2 * (W.card : ℝ) / (L : ℝ)
    have hm : (K : ℝ) - (supportBoundaryCount Q W : ℝ) / 2 ≤ 2 * (W.card : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL).mpr (by nlinarith)
    linarith
  have hBase : 1 ≤ ENNReal.ofReal (cavityCharge ((d + 1 : ℕ) : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_cavityCharge_of_large (by exact_mod_cast (show 4 < d + 1 by omega)))
  have hPow : (ENNReal.ofReal (cavityCharge ((d + 1 : ℕ) : ℝ))) ^ K ≤
      (ENNReal.ofReal (cavityCharge ((d + 1 : ℕ) : ℝ))) ^ k := by
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le hBase hKk
  exact hCharge.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow zero_le) zero_le) zero_le)

end PEPSProofs.ReadoutBorn

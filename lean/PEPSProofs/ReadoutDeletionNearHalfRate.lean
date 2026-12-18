import PEPSProofs.FiniteCertificates
import PEPSProofs.ReadoutContourCountTorusSum
import PEPSProofs.ReadoutDeletionNearHalfSupport

/-! The sharp loss from readout effects near the fair-coin endpoint. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The noised fourth-root spin loss divided by the per-site
ball-denominator comparison. -/
def nearHalfReadoutInflation (q : ℝ) : ℝ := (2 - 2 * q) ^ 2 / (2 * q) ^ 3

def nearHalfReadoutBase (q : ℝ) : ℝ := (990025 / 1000000) * nearHalfReadoutInflation q

theorem nearHalfReadoutInflation_pos {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2) :
    0 < nearHalfReadoutInflation q := by
  unfold nearHalfReadoutInflation
  have : 0 < 2 - 2 * q := by linarith
  positivity

theorem nearHalfReadoutBase_lt {q : ℝ} (hq : 499 / 1000 ≤ q) (hq₁ : q ≤ 1 / 2) :
    nearHalfReadoutBase q < 99998 / 100000 := by
  have hPos : 0 < q := by linarith
  have hNum : (2 - 2 * q) ^ 2 ≤ (2 - 2 * (499 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hDen : (2 * (499 / 1000 : ℝ)) ^ 3 ≤ (2 * q) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hLe : nearHalfReadoutInflation q ≤ nearHalfReadoutInflation (499 / 1000) := by
    unfold nearHalfReadoutInflation
    exact div_le_div₀ (by positivity) hNum (by norm_num) hDen
  have hCorner : nearHalfReadoutBase (499 / 1000) < 99998 / 100000 := by
    have hCert := PEPSProofs.Readout.true_history_at_six
    have hCert' :
        (990025 / 1000000 : ℝ) * (1 + (1 - 2 * (499 / 1000))) ^ 2 /
          (1 - (1 - 2 * (499 / 1000))) ^ 3 < 99998 / 100000 := by
      dsimp only at hCert
      have hc := (Rat.cast_lt (K := ℝ)).2 hCert
      push_cast at hc
      exact hc
    have hEq : nearHalfReadoutBase (499 / 1000) =
        (990025 / 1000000 : ℝ) * (1 + (1 - 2 * (499 / 1000))) ^ 2 /
          (1 - (1 - 2 * (499 / 1000))) ^ 3 := by
      unfold nearHalfReadoutBase nearHalfReadoutInflation
      ring
    rwa [hEq]
  exact (mul_le_mul_of_nonneg_left hLe (by norm_num)).trans_lt hCorner

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The noised one-support bound in the manuscript. The conditional
costs and numerator enter in their product before the comparison factor. -/
theorem torus_nearHalf_sharpExteriorContribution_bound {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1 / 2) (hD : D ≠ 0)
    (h : TorusVertex L L → Option (Fin 2)) (B C : Finset (TorusVertex L L))
    (v : TorusVertex L L) {n : ℕ} (S : RootedTorusSupport v n) (a : Fin 2) (hv' : h v = none)
    (hSC : S.val ⊆ C) (hCW : C ⊆ closedSupportNeighborhood (torusGraph L L) S.val)
    (cost : ReadoutNearHalfCosts (G := torusGraph L L) (D := D) q h B S.val C) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionSharpActivity q h B S.val v a x ^ (4 : ℕ)
      ∂gaussianGraphLaw (torusGraph L L) D 2) ≤ A)
    (f : ℝ)
    (hTraced : A ^ (1 / 4 : ℝ) * cost.combined ≤ ENNReal.ofReal (((2 - 2 * q) ^ 2) ^ n * f)) :
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S.val v a)
      ∂gaussianGraphLaw (torusGraph L L) D 2) ≤
      ENNReal.ofReal (((2 * q) ^ 2)⁻¹ * nearHalfReadoutInflation q ^ n * f) *
        ∫⁻ x, deletionExteriorHistoryDensity q h S.val x ∂gaussianGraphLaw (torusGraph L L) D 2 := by
  let Q := torusGraph L L
  let W := closedSupportNeighborhood Q S.val
  have hCount : (W ∩ B).card ≤ 3 * n + 2 := by
    have h1 : (W ∩ B).card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : W.card ≤ n + supportBoundaryCount Q S.val :=
      (closedSupportNeighborhood_card_le Q S.val).trans_eq
        (congrArg (· + supportBoundaryCount Q S.val) S.property.2.1)
    have h3 : supportBoundaryCount Q S.val ≤ 2 * n + 2 := torusSupport_boundary_le_twice_card_add_two S
    omega
  have hqPos : 0 < 2 * q := by positivity
  have hqLe : 2 * q ≤ 1 := by linarith
  have hPow : ((2 * q) ^ (W ∩ B).card)⁻¹ ≤ ((2 * q) ^ (3 * n + 2))⁻¹ :=
    inv_anti₀ (pow_pos hqPos _) (pow_le_pow_of_le_one hqPos.le hqLe hCount)
  have hBound := nearHalf_sharpExteriorContribution_bound hq hq₁ hD h B S.val C v a
    S.property.1 hv' hSC hCW cost A hAct
  have hCoef : ENNReal.ofReal (((2 * q) ^ (W ∩ B).card)⁻¹) * (A ^ (1 / 4 : ℝ) * cost.combined) ≤
      ENNReal.ofReal (((2 * q) ^ 2)⁻¹ * nearHalfReadoutInflation q ^ n * f) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hPow) hTraced).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold nearHalfReadoutInflation
    rw [pow_add, pow_mul, mul_inv, div_pow, div_eq_mul_inv]
    ring
  exact hBound.trans (mul_le_mul_of_nonneg_right hCoef zero_le)

end PEPSProofs.ReadoutBorn

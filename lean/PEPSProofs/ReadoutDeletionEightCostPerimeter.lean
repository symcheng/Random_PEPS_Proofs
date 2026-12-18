import PEPSProofs.ReadoutDeletionEightCostPlan
import PEPSProofs.ReadoutDeletionEightPlanPerimeter

/-! Express the core and leaf costs in the same perimeter variables
as the local shape certificate. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The ordinary deletion component of the manuscript's support
weight, after adjoining the true leaves. -/
def readoutEightDeletionPerimeterTariff (n b ell : ℕ) : ℝ :=
  (5273 / 5000 : ℝ) ^ n * (41 / 40 : ℝ) ^ ((b : ℝ) / 2) *
    ((131 / 100 : ℝ) / ((5273 / 5000 : ℝ) * (41 / 40))) ^ ell

private theorem readoutEight_coreLeaf_perimeter {m n b c ell : ℕ}
    (hCard : m + ell = n) (hBoundary : b + 2 * ell = c) :
    (ENNReal.ofReal (5273 / 5000 : ℝ)) ^ m *
        (ENNReal.ofReal (41 / 40 : ℝ)) ^ ((b : ℝ) / 2) *
        (ENNReal.ofReal (131 / 100 : ℝ)) ^ ell =
      ENNReal.ofReal (readoutEightDeletionPerimeterTariff n c ell) := by
  rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (131 / 100 : ℝ)),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (41 / 40 : ℝ)) (by positivity),
    ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (5273 / 5000 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold readoutEightDeletionPerimeterTariff
  have hCR : (b : ℝ) + 2 * (ell : ℝ) = c := by exact_mod_cast hBoundary
  have hPow : (c : ℝ) / 2 = (b : ℝ) / 2 + (ell : ℝ) := by linarith
  rw [← hCard, pow_add, hPow, Real.rpow_add (by positivity), Real.rpow_natCast,
    div_pow (131 / 100 : ℝ) _ ell, mul_pow (5273 / 5000 : ℝ) (41 / 40) ell]
  have hK : (5273 / 5000 : ℝ) ^ ell ≠ 0 := by positivity
  have hJ : (41 / 40 : ℝ) ^ ell ≠ 0 := by positivity
  field_simp [hK, hJ]

/-- Exactly the shape certificate's perimeter weight, apart from the
bounded initial square. The leaf boundary identity refers to the
actual core and closed neighborhood. -/
theorem ReadoutNearHalfCosts.ofCoreOrder_combined_le_perimeter (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2))
    (B S C : Finset V) (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    (order : ReadoutEightCoreOrder G ∅ C) (hDegree : ∀ v, G.degree v = 4)
    (hc : order.allPredecessors) (hSeed : order.tally.seedPairs ≤ 1) (hStartup : order.tally.startupSingles ≤ 2)
    (hBoundary : supportBoundaryCount G C + 2 * (closedSupportNeighborhood G S \ C).card =
      supportBoundaryCount G (closedSupportNeighborhood G S)) :
    (ReadoutNearHalfCosts.ofCoreOrder hD hq hq₁ h B S C hSC hCW order).combined ≤
      readoutEightCoreStartupPrefactor *
        ENNReal.ofReal (readoutEightDeletionPerimeterTariff
          (closedSupportNeighborhood G S).card (supportBoundaryCount G (closedSupportNeighborhood G S))
          (closedSupportNeighborhood G S \ C).card) := by
  rw [ReadoutNearHalfCosts.ofCoreOrder_combined]
  have hCard := Finset.card_sdiff_add_card_eq_card hCW
  refine (mul_le_mul_of_nonneg_right
    (order.tariff_le_perimeter_of_square_start hDegree hc hSeed hStartup) zero_le).trans_eq ?_
  rw [mul_assoc]
  exact congrArg (readoutEightCoreStartupPrefactor * ·)
    (readoutEight_coreLeaf_perimeter (by omega : C.card + (closedSupportNeighborhood G S \ C).card =
      (closedSupportNeighborhood G S).card) hBoundary)

end PEPSProofs.ReadoutBorn

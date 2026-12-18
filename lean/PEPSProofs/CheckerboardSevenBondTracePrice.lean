import PEPSProofs.CheckerboardSevenBondTransfer

/-! Close the last traced dimer with the same angular and radial bounds as the mixed table. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped ENNReal
open SevenDimerCertificate
set_option maxRecDepth 4096

theorem trace_cubes :
    radialMajorantQ (14 * 7) * radialMajorantQ (14 * 7) * angularUpper 14 14 ^ 3 ≤
      (11384288 / 10000000 : ℚ) ^ 3 := by
  decide +kernel

theorem small_trace : SmallTrace := by
  unfold SmallTrace tracePairCost
  rw [readoutDimerDimensionMoment_eq_frobenius (by decide) (by decide) (by decide) (by norm_num)]
  exact gaussianDimer_of_cubes (by decide) (by decide) (by norm_num) trace_cubes

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L

/-- Simultaneous conditional bounds for all 15 no-gift moves. No price or
integral estimate remains as a hypothesis, including for the smallest pair. -/
theorem zero_move {black : TV → Bool} {T U H : Finset TV} {p q : TV → ℕ}
    {b : CheckerboardSevenBlock} (y : H → Fin 2) (B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (hm : Move black U p T q b 0) :
    afterSeed (torusGraph L L) H y B T U
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint b 0 : ℝ))
      (ENNReal.ofReal (tracedTarget b 0 : ℝ)) := by
  by_cases hb : b.internalEdge = 1
  · exact pair_move small_trace y B hH hm hb rfl
  exact plain_move y B hH hm hb rfl

end PEPSProofs.ReadoutBorn.CheckerboardSeven

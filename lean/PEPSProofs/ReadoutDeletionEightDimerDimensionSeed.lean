import PEPSProofs.ReadoutDeletionEightDimerDimensionBond
import PEPSProofs.ReadoutDeletionEightDimerSeedNative

/-! The zero-closed-leg pair also keeps its finite seed bound as the
internal bond grows. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readoutDimerSeedBound_le_six {D : ℕ} (hD : 6 ≤ D) {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerSeedBound D r ≤ readoutDimerSeedBound 6 r := by
  have hr₀ : 0 ≤ r := by linarith
  unfold readoutDimerSeedBound
  rw [← readoutDimerDimensionMoment_eq_frobenius (by decide) (by decide) (by omega : 0 < D) hr₀,
    ← readoutDimerDimensionMoment_eq_frobenius (by decide) (by decide) (by decide : 0 < (6 : ℕ)) hr₀]
  exact readoutDimerDimensionMoment_le_bond (by decide) hD 2 2 hr

namespace ReadoutGraphDimer

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The original fully active traced seed has a finite common charge
at every bond dimension at least six. -/
theorem readoutCut_traced_initial_dimer_moment_uniform (P : ReadoutGraphDimer G)
    {D : ℕ} (hD : 6 ≤ D) (U : Finset V) (hU : P.sites ⊆ U)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      (readoutDimerSeedBound 6 (8 / 3)) := by
  have hMoment := P.readoutCut_traced_initial_dimer_moment hD U hU hq hq₁ h hL hR
  unfold ReadoutCutRatioMoment at hMoment ⊢
  exact hMoment.mono fun _ hCost ↦ hCost.trans (readoutDimerSeedBound_le_six hD (by norm_num))

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

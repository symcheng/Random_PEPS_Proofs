import PEPSProofs.ReadoutDeletionEightShapeGeometry
import PEPSProofs.ReadoutDeletionEightShapeWindow

/-! Connect the localized D=6 shape count to the fully traced envelope for
the near-half readout theorem. This separates finite window, global
shape-count, and Gaussian integration inputs. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The exact local-to-global hypotheses for the ordinary (D=6) window
certificate. Singleton shapes are bounded separately because the local rule
requires every occupied center to have an occupied neighbor. -/
structure ReadoutEightShapeWindowBound (counts : ReadoutEightShapeCounts)
    (weight : ∀ (L : ℕ) [NeZero L], TorusVertex L L → Finset (TorusVertex L L) → ℝ) where
  prefactor : ℝ
  prefactor_pos : 0 < prefactor
  seam : ℝ
  seam_one_le : 1 ≤ seam
  mass_pos : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (v : TorusVertex L L) (n : ℕ) (S : RootedTorusSupport v n) (i : Fin 3),
      0 < counts.mass L i v S.val
  small : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (v : TorusVertex L L) (n : ℕ), n < 2 → ∀ S : RootedTorusSupport v n,
      weight L v S.val ≤ (prefactor * Real.exp (8 * (1037576 / 10000000))) *
        ((990025 / 1000000) * seam ^ ((L : ℝ)⁻¹)) ^ n *
          ∏ i, counts.mass L i v S.val ^ readoutEightShapeExponent i
  windows : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (v : TorusVertex L L) (n : ℕ), 2 ≤ n → ∀ S : RootedTorusSupport v n,
      ∃ (residual : TorusVertex L L → ℝ) (balance : ℝ), balance ≤ 8 ∧
        (∀ x ∈ readoutEightActiveWindows S.val,
          residual x ≤ (if x ∈ S.val then Real.log (99 / 100) else 0) + 1 / 1000000) ∧
        Real.log (weight L v S.val) -
          (∑ i, readoutEightShapeExponent i * Real.log (counts.mass L i v S.val)) ≤
          Real.log prefactor + (n : ℝ) * ((L : ℝ)⁻¹ * Real.log seam) +
            (1037576 / 10000000) * balance +
              ∑ x ∈ readoutEightActiveWindows S.val, residual x

/-- The same shape rate as the ordinary direct Born proof, before the
noise inflation in `ReadoutDeletionNearHalfStep`. -/
theorem ReadoutEightShapeWindowBound.size_bound
    {counts : ReadoutEightShapeCounts}
    {weight : ∀ (L : ℕ) [NeZero L], TorusVertex L L → Finset (TorusVertex L L) → ℝ}
    (windows : ReadoutEightShapeWindowBound counts weight)
    (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hL : 4 ≤ L)
    (v : TorusVertex L L) (n : ℕ) :
    ∑ S : RootedTorusSupport v n, weight L v S.val ≤
      ((windows.prefactor * Real.exp (8 * (1037576 / 10000000))) * counts.prefactor) *
        (contourPrefactor n *
          ((990025 / 1000000) * (windows.seam * counts.seam) ^ ((L : ℝ)⁻¹)) ^ n) := by
  apply counts.size_bound (mul_pos windows.prefactor_pos (Real.exp_pos _)) windows.seam_one_le
    weight ?_ L hL v n
  intro L _ _ _ hL v n S
  by_cases hn : n < 2
  · exact windows.small L hL v n hn S
  · obtain ⟨residual, balance, hBalance, hLocal, hDecompose⟩ :=
      windows.windows L hL v n (Nat.le_of_not_gt hn) S
    have hCard : S.val.card = n := S.property.2.1
    have hMajorant := readoutEight_majorant_of_window_residual S.val
      (readoutEightActiveWindows S.val) (subset_readoutEightActiveWindows S.val)
      (card_readoutEightActiveWindows_le S.val) residual hLocal (L := L)
      windows.prefactor_pos (zero_lt_one.trans_le windows.seam_one_le)
      (fun i ↦ counts.mass L i v S.val) (windows.mass_pos L hL v n S) hBalance
      (by simpa only [hCard] using hDecompose)
    simpa only [hCard] using hMajorant

/-- The geometric inputs produce the original envelope once the independent
Gaussian activity and deletion-cost inequality is supplied. -/
def ReadoutEightShapeWindowBound.toTracedEnvelope
    {counts : ReadoutEightShapeCounts}
    {weight : ∀ (L : ℕ) [NeZero L], TorusVertex L L → Finset (TorusVertex L L) → ℝ}
    (windows : ReadoutEightShapeWindowBound counts weight) (D : ℕ) (q : ℝ)
    (hweight : ∀ (L : ℕ) [NeZero L] (v : TorusVertex L L) (S : Finset (TorusVertex L L)),
      0 ≤ weight L v S)
    (hcost : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
      ∀ (h : TorusVertex L L → Option (Fin 2)) (B : Finset (TorusVertex L L))
        (v : TorusVertex L L) (a : Fin 2) (n : ℕ) (S : RootedTorusSupport v n),
        h v = none → v ∈ B → ¬ S.val ⊆ B →
      ∃ (C : Finset (TorusVertex L L))
        (cost : ReadoutNearHalfCosts (G := torusGraph L L) (D := D) q h B S.val C) (A : ℝ≥0∞),
        S.val ⊆ C ∧ C ⊆ closedSupportNeighborhood (torusGraph L L) S.val ∧
        (∫⁻ x, deletionSharpActivity q h B S.val v a x ^ (4 : ℕ) ∂gaussianGraphLaw (torusGraph L L) D 2) ≤ A ∧
        A ^ (1 / 4 : ℝ) * cost.combined ≤ ENNReal.ofReal (((2 - 2 * q) ^ 2) ^ n * weight L v S.val)) :
    ReadoutNearHalfTracedEnvelope D q where
  seam := windows.seam * counts.seam
  seam_one_le := one_le_mul_of_one_le_of_one_le windows.seam_one_le counts.seam_one_le
  prefactor := (windows.prefactor * Real.exp (8 * (1037576 / 10000000))) * counts.prefactor
  prefactor_pos := mul_pos (mul_pos windows.prefactor_pos (Real.exp_pos _)) counts.prefactor_pos
  weight := weight
  nonnegative := hweight
  size_bound := windows.size_bound
  activity_and_cost := hcost

end PEPSProofs.ReadoutBorn

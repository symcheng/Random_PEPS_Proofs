import PEPSProofs.ReadoutDeletionEightShapeReduction
import PEPSProofs.ReadoutDeletionEightShapeTorusWord
import PEPSProofs.ReadoutDeletionEightShapeWindowIdentity
import PEPSProofs.ReadoutDeletionEightShapeWindowVerified

/-! Insert the checked local (D=6) inequality into the actual torus shape
sum. The counting laws and the Euler decomposition are its global inputs. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def readoutEightTorusShapeResidual (S : Finset (TorusVertex L L)) (x : TorusVertex L L) : ℝ :=
  readoutEightWindowResidual (readoutEightTorusWord S x)

theorem readoutEight_torusShapeResidual_le (S : Finset (TorusVertex L L))
    (hConn : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (hSize : 2 ≤ S.card) (x : TorusVertex L L) :
    readoutEightTorusShapeResidual S x ≤
      (if x ∈ S then Real.log (99 / 100) else 0) + 1 / 1000000 := by
  simpa [readoutEightTorusShapeResidual, readoutEightTorusWord] using
    readoutEight_windowResidual_le (readoutEightTorusWord S x)
      (readoutEight_torusWord_valid S hConn hSize x)

theorem readoutEight_torusShapeResidual_sum_eq (S : Finset (TorusVertex L L)) :
    ∑ x, readoutEightTorusShapeResidual S x =
      ∑ x ∈ readoutEightActiveWindows S, readoutEightTorusShapeResidual S x := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [readoutEightTorusShapeResidual, readoutEight_torusWord_eq_free_of_not_active S x hx,
    readoutEight_windowResidual_free]

/-- The actual checked torus scores supply the local-to-global window sum. -/
theorem readoutEight_torusShapeResidual_sum_le (S : Finset (TorusVertex L L))
    (hConn : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (hSize : 2 ≤ S.card) :
    ∑ x, readoutEightTorusShapeResidual S x ≤
      (S.card : ℝ) * (Real.log (99 / 100) + 25 / 1000000) := by
  rw [readoutEight_torusShapeResidual_sum_eq]
  exact readoutEight_sum_window_residual_le S (readoutEightActiveWindows S)
    (subset_readoutEightActiveWindows S) (card_readoutEightActiveWindows_le S)
    (readoutEightTorusShapeResidual S) (fun x _ ↦ readoutEight_torusShapeResidual_le S hConn hSize x)

end PEPSProofs.ReadoutBorn

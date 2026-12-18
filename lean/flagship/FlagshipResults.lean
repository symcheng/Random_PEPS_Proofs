import PEPSProofs.LowCornerTheorem
import CostBounds

/-!
The two changed statements in the flagship manuscript.  Quantify the
polynomial certificates separately from the input size and tolerances.
The very same cost expressions occur in the two evaluator specifications.
-/

namespace PEPSProofs.Flagship

open FrontierFive LowCorner Release

/-- fd:thm:lowcorner, with the ordering (bond dimension, physical dimension). -/
theorem lowCorner (L D p : ℕ) (hL : 3 ≤ L)
    (h : (D = 3 ∧ p = 2) ∨ (D = 4 ∧ p = 2) ∨ (D = 2 ∧ p = 3)) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by omega⟩
    Guarantees L D p ∧
      PolynomialCost (fun N ε η ↦ uniformNormCostBound N D p (scale D 1) exponent ε η) ∧
      ∀ m, PolynomialCost (fun N ε η ↦
        uniformObservablesCostBound N D p m (scale D (max m 2)) exponent ε η) := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by omega⟩
  exact ⟨LowCorner.lowCorner L D p hL h, PolynomialCost.norm D p _ _,
    fun m ↦ PolynomialCost.uniform_outputs D p m _ _⟩

/-- ext:thm:fullobservables, with no dimension restrictions beyond the
ones in the statement. The same algorithm returns all four estimates. -/
theorem fullObservables (L D p : ℕ) (hL : 3 ≤ L) (hp : 2 ≤ p) (hD : 2 ≤ D)
    (hne : (p, D) ≠ (2, 2)) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by omega⟩
    ObservableGuarantees L D p (paperScale D p) (paperExponent D p) ∧
      ∀ m, PolynomialCost (fun N ε η ↦
        uniformObservablesCostBound N D p m (paperScale D p (max m 2)) (paperExponent D p) ε η) := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by omega⟩
  refine ⟨?_, fun m ↦ PolynomialCost.uniform_outputs D p m _ _⟩
  intro m hm
  exact LowCorner.fullObservables L D p hL hp hD hne hm

end PEPSProofs.Flagship

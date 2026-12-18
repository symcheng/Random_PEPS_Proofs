import PEPSProofs.FrontierFiveBasis
import PEPSProofs.FrontierSectors
import PEPSProofs.FrontierParseval

/-! The bond-five specialization of the frontier coordinate decomposition. -/

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius InnerProductSpace

namespace PEPSProofs.FrontierFiveParseval

open FrontierFiveBasis FrontierSectors

noncomputable section

abbrev fullBasis := FrontierTracelessBasis.fullBasis 5

export FrontierParseval (readRight readRight_apply readRight_one)

variable {α : Type*}

abbrev LegDirection := FrontierParseval.LegDirection 5

abbrev sectorObservable := @FrontierParseval.sectorObservable 5

abbrev registerLabels := @FrontierParseval.registerLabels 5

abbrev fullProductObservable := @FrontierParseval.fullProductObservable 5

abbrev fullProductBasis := FrontierParseval.fullProductBasis 5

theorem traceless_parseval (A : Matrix (Fin 5) (Fin 5) ℂ) (hA : A.trace = 0) :
    (∑ j : Direction, ‖(A * observable j).trace‖ ^ 2) = ‖A‖ ^ 2 :=
  FrontierTracelessBasis.traceless_parseval A hA

theorem readRight_rightTracelessPart (A : Matrix (α × Fin 5) (α × Fin 5) ℂ)
    (H : Matrix (Fin 5) (Fin 5) ℂ) (hH : H.trace = 0) :
    readRight (rightTracelessPart A) H = readRight A H :=
  FrontierParseval.readRight_rightTracelessPart A H hH

theorem right_parseval [Fintype α] (A : Matrix (α × Fin 5) (α × Fin 5) ℂ) :
    (∑ j : Direction, ‖readRight A (observable j)‖ ^ 2) = ‖rightTracelessPart A‖ ^ 2 :=
  FrontierParseval.right_parseval A

theorem projectedMarginalSquared_eq_coordinates (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (choose : Fin n → Bool) :
    projectedMarginalSquared n α A choose =
      ∑ j : (∀ i, LegDirection (choose i)), ‖readRight A (sectorObservable n choose j)‖ ^ 2 :=
  FrontierParseval.projectedMarginalSquared_eq_coordinates n A choose

theorem sectorSquared_eq_coordinates (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (choose : Fin n → Bool) :
    sectorSquared n α A choose = (1 / 5 : ℝ) ^ omittedCount choose *
      (∑ j : (∀ i, LegDirection (choose i)), ‖readRight A (sectorObservable n choose j)‖ ^ 2) :=
  FrontierParseval.sectorSquared_eq_coordinates n A choose

theorem sectorObservable_all_traceless (n : ℕ) (label : Fin n → Direction) :
    sectorObservable n (fun _ => true) label =
      (productObservable label).submatrix (registerLabels n) (registerLabels n) :=
  FrontierParseval.sectorObservable_all_traceless n label

theorem projectedMarginalSquared_eq_zero_iff (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (choose : Fin n → Bool) :
    projectedMarginalSquared n α A choose = 0 ↔
      ∀ j : (∀ i, LegDirection (choose i)), readRight A (sectorObservable n choose j) = 0 :=
  FrontierParseval.projectedMarginalSquared_eq_zero_iff n A choose

theorem fullProductObservable_hermitian (n : ℕ) (j : Fin n → Option Direction) :
    (fullProductObservable n j).IsHermitian :=
  FrontierParseval.fullProductObservable_hermitian n j

open Classical in
theorem fullProductObservable_pair_trace (n : ℕ) (a b : Fin n → Option Direction) :
    (fullProductObservable n a * fullProductObservable n b).trace = if a = b then 1 else 0 :=
  FrontierParseval.fullProductObservable_pair_trace n a b

end

end PEPSProofs.FrontierFiveParseval

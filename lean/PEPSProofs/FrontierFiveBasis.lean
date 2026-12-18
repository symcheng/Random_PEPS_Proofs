import PEPSProofs.FrontierTracelessBasis
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Trace-free Hilbert–Schmidt coordinates for five-dimensional frontier legs. -/

open Matrix
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFiveBasis

abbrev Upper := FrontierTracelessBasis.Upper 5

abbrev Direction := FrontierTracelessBasis.Direction 5

theorem card_direction : Fintype.card Direction = 24 :=
  FrontierTracelessBasis.card_direction 5

/-- The bond-five specialization of the normalized Hermitian observables. -/
noncomputable def observable (a : Direction) : Matrix (Fin 5) (Fin 5) ℂ :=
  FrontierTracelessBasis.observable a

theorem observable_hermitian (a : Direction) : (observable a).IsHermitian :=
  FrontierTracelessBasis.observable_hermitian a

theorem observable_trace (a : Direction) : (observable a).trace = 0 :=
  FrontierTracelessBasis.observable_trace a

theorem observable_pair_trace (a b : Direction) :
    (observable a * observable b).trace = if a = b then 1 else 0 :=
  FrontierTracelessBasis.observable_pair_trace a b

/-- A product of trace-free directions on the selected frontier legs. -/
noncomputable def productObservable {o : ℕ} (a : Fin o → Direction) :
    Matrix (Fin o → Fin 5) (Fin o → Fin 5) ℂ :=
  fun r s => ∏ j, observable (a j) (r j) (s j)

theorem card_product_directions (o : ℕ) : Fintype.card (Fin o → Direction) = 24 ^ o :=
  FrontierTracelessBasis.card_product_directions 5 o

theorem productObservable_hermitian {o : ℕ} (a : Fin o → Direction) : (productObservable a).IsHermitian :=
  FrontierTracelessBasis.productObservable_hermitian a

theorem productObservable_trace {o : ℕ} (ho : 0 < o) (a : Fin o → Direction) :
    (productObservable a).trace = 0 :=
  FrontierTracelessBasis.productObservable_trace ho a

/-- The product trace pairing factors leg by leg and detects exactly equality
of all the coordinate labels. -/
theorem productObservable_pair_trace {o : ℕ} (a b : Fin o → Direction) :
    (productObservable a * productObservable b).trace = if a = b then 1 else 0 :=
  FrontierTracelessBasis.productObservable_pair_trace a b

theorem productObservable_frobenius_sq {o : ℕ} (a : Fin o → Direction) :
    ‖productObservable a‖ ^ 2 = 1 :=
  FrontierTracelessBasis.productObservable_frobenius_sq a

/-- Number the product basis by the same `Fin (5^o)` virtual register as the
Haar frontier estimate. The observable labels themselves still record the legs. -/
noncomputable def numberedObservable {o : ℕ} (a : Fin o → Direction) :
    Matrix (Fin (5 ^ o)) (Fin (5 ^ o)) ℂ :=
  let e : Fin (5 ^ o) ≃ (Fin o → Fin 5) :=
    (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans (Fintype.equivFin _).symm
  (productObservable a).submatrix e e

theorem numberedObservable_hermitian {o : ℕ} (a : Fin o → Direction) : (numberedObservable a).IsHermitian :=
  FrontierTracelessBasis.numberedObservable_hermitian a

theorem numberedObservable_trace {o : ℕ} (ho : 0 < o) (a : Fin o → Direction) :
    (numberedObservable a).trace = 0 :=
  FrontierTracelessBasis.numberedObservable_trace ho a

theorem numberedObservable_frobenius_sq {o : ℕ} (a : Fin o → Direction) : ‖numberedObservable a‖ ^ 2 = 1 :=
  FrontierTracelessBasis.numberedObservable_frobenius_sq a

/-- Number the `24^o` multi-indices for use in a finite Haar endpoint. -/
noncomputable def directionsEquiv (o : ℕ) : Fin (24 ^ o) ≃ (Fin o → Direction) :=
  FrontierTracelessBasis.directionsEquiv 5 o

end PEPSProofs.FrontierFiveBasis

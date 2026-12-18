import PEPSProofs.FrontierHaarBoundary

/-! Match the recursive Haar readout with the joint tensor-product coordinates. -/

open Matrix
open scoped Matrix.Norms.Frobenius Kronecker BigOperators

namespace PEPSProofs.FrontierHaar

noncomputable section

variable {D : ℕ}

/-- One selected product-basis coordinate at each endpoint. -/
def BoundaryDirection : List (Endpoint D) → Type
  | [] => Unit
  | e :: es => Fin ((D ^ 2 - 1) ^ e.selected) × BoundaryDirection es

instance (es : List (Endpoint D)) : Fintype (BoundaryDirection es) := by
  induction es with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons e es ih => exact inferInstanceAs (Fintype (Fin ((D ^ 2 - 1) ^ e.selected) × BoundaryDirection es))

/-- The lifted tensor-product observable at a joint Haar sample. -/
def boundaryRotatedObservable : (es : List (Endpoint D)) →
    BoundarySample es → BoundaryDirection es → BoundaryMatrix es
  | [], _, _ => 1
  | e :: es, U, j => e.rotated j.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 j.2

/-- The tensor product of all rotations, in the order of the boundary index. -/
def boundaryAction : (es : List (Endpoint D)) → BoundarySample es → BoundaryMatrix es
  | [], _ => 1
  | e :: es, U => (U.1 : Matrix (Fin e.Dim) (Fin e.Dim) ℂ) ⊗ₖ boundaryAction es U.2

/-- The identity sample in the product of endpoint unitary groups. -/
def boundaryIdentity : (es : List (Endpoint D)) → BoundarySample es
  | [] => ()
  | _ :: es => (1, boundaryIdentity es)

private theorem readEndpoint_trace_mul {m : ℕ} {S : Type*} [Fintype S]
    (A : Matrix (Fin m × S) (Fin m × S) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (C : Matrix S S ℂ) : (readEndpoint A B * C).trace = (A * (B ⊗ₖ C)).trace := by
  change (∑ s : S, ∑ t : S, (∑ i : Fin m, ∑ j : Fin m, A (i, s) (j, t) * B j i) * C t s) =
    ∑ x : Fin m × S, ∑ y : Fin m × S, A x y * (B y.1 x.1 * C y.2 x.2)
  simp only [Finset.sum_mul, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The recursive Haar readout sums exactly the squared joint trace coordinates. -/
theorem boundaryEnergy_eq_sum_trace (es : List (Endpoint D)) (A : BoundaryMatrix es) (U : BoundarySample es) :
    boundaryEnergy es A U =
      ∑ j : BoundaryDirection es, ‖(A * boundaryRotatedObservable es U j).trace‖ ^ 2 := by
  induction es with
  | nil =>
    change Matrix Unit Unit ℂ at A
    change ‖A‖ ^ 2 = ∑ _ : Unit, ‖(A * 1).trace‖ ^ 2
    simp [Matrix.frobenius_norm_sq_eq_sum, Matrix.trace]
  | cons e es ih =>
    change Matrix (Fin e.Dim × BoundaryIndex es) (Fin e.Dim × BoundaryIndex es) ℂ at A
    change (∑ j, boundaryEnergy es (readEndpoint A (e.rotated j U.1)) U.2) =
      ∑ j : Fin ((D ^ 2 - 1) ^ e.selected) × BoundaryDirection es,
        ‖(A * (e.rotated j.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 j.2)).trace‖ ^ 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [readEndpoint_trace_mul]

/-- The rotated observable is the unrotated observable conjugated by the
tensor product of the endpoint unitaries. -/
theorem boundaryRotatedObservable_eq_conj (es : List (Endpoint D))
    (U : BoundarySample es) (j : BoundaryDirection es) :
    boundaryRotatedObservable es U j =
      boundaryAction es U * boundaryRotatedObservable es (boundaryIdentity es) j *
        (boundaryAction es U)ᴴ := by
  induction es with
  | nil => simp [boundaryRotatedObservable, boundaryAction]
  | cons e es ih =>
    change e.rotated j.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 j.2 = _
    rw [ih]
    simp only [boundaryAction, boundaryIdentity, boundaryRotatedObservable, Endpoint.rotated,
      OneMemClass.coe_one, star_one, Matrix.one_mul, Matrix.mul_one]
    change _ = (((U.1 : Matrix (Fin e.Dim) (Fin e.Dim) ℂ) ⊗ₖ boundaryAction es U.2) *
      (bathLift e.bath (e.observable j.1) ⊗ₖ boundaryRotatedObservable es (boundaryIdentity es) j.2) *
      (((U.1 : Matrix (Fin e.Dim) (Fin e.Dim) ℂ) ⊗ₖ boundaryAction es U.2)ᴴ))
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rfl

/-- Moving the joint rotation onto the density gives the same fixed-observable energy. -/
theorem boundaryEnergy_eq_conj (es : List (Endpoint D)) (A : BoundaryMatrix es) (U : BoundarySample es) :
    boundaryEnergy es A U =
      boundaryEnergy es ((boundaryAction es U)ᴴ * A * boundaryAction es U) (boundaryIdentity es) := by
  rw [boundaryEnergy_eq_sum_trace, boundaryEnergy_eq_sum_trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [boundaryRotatedObservable_eq_conj]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (boundaryAction es U)ᴴ]
  simp only [Matrix.mul_assoc]

end

end PEPSProofs.FrontierHaar

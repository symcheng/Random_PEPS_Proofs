import PEPSProofs.CheckerboardSevenGiftDimerTrace
import Mathlib.GroupTheory.Perm.Cycle.Type
import QICLean.Algebra.HermitianTracePower

/-! Factorization of the checkerboard dimer replica trace over the
cycles of the actual copy permutation. -/

open Matrix MeasureTheory TensorPower PermutationRepresentation
open scoped BigOperators
noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The cycle partition of the replica labels, retaining singleton
cycles as required by the Wick formula. -/
def replicaCycleSetoid {k : ℕ} (σ : Equiv.Perm (Fin k)) : Setoid (Fin k) :=
  ⟨σ.SameCycle, ⟨Equiv.Perm.SameCycle.refl σ, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩⟩

abbrev ReplicaCycles {k : ℕ} (σ : Equiv.Perm (Fin k)) := Quotient (replicaCycleSetoid σ)

private instance replicaCycles_fintype {k : ℕ} (σ : Equiv.Perm (Fin k)) : Fintype (ReplicaCycles σ) :=
  Fintype.ofFinite _

def replicaCycleOf {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) : ReplicaCycles σ :=
  Quotient.mk _ i

/-- Number of labels in a replica cycle, including for a fixed point
of the copy permutation. -/
def replicaCycleLength {k : ℕ} {σ : Equiv.Perm (Fin k)} (c : ReplicaCycles σ) : ℕ := by
  classical
  exact Fintype.card {i : Fin k // replicaCycleOf σ i = c}

private theorem fixedCopy_eq_of_sameCycle {I : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (f : Fin k → I) (hf : copyPerm I k σ f = f) {i j : Fin k} (hij : σ.SameCycle i j) :
    f i = f j := by
  have hStep (a : Fin k) : f (σ a) = f a := by
    have h := congrFun hf (σ a)
    simpa only [copyPerm_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h.symm
  have hPow (n : ℕ) : f ((σ ^ n) i) = f i := by
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ', Equiv.Perm.mul_apply, hStep, hn]
  obtain ⟨n, _, _, h⟩ := hij.exists_pow_eq σ
  exact (h ▸ hPow n).symm

private def fixedCopyCycleEquiv (I : Type*) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    {f : Fin k → I // copyPerm I k σ f = f} ≃ (ReplicaCycles σ → I) where
  toFun f := Quotient.lift f.val (fun _ _ h ↦ fixedCopy_eq_of_sameCycle σ f.val f.property h)
  invFun g := ⟨fun i ↦ g (replicaCycleOf σ i), by
    ext i
    apply congrArg g
    exact Quotient.sound (Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl σ i)).symm⟩
  left_inv f := Subtype.ext (funext fun _ ↦ rfl)
  right_inv g := funext fun c ↦ Quotient.inductionOn c (fun _ ↦ rfl)

/-- An exact cycle factorization of the weighted fixed-color sum. This
is the power-sum product that appears beside the Vandermonde in the
character calculation. -/
theorem fixedCopy_weighted_sum_eq_cycle_prod {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
    {k : ℕ} (σ : Equiv.Perm (Fin k)) (y : I → R) :
    (∑ f : Fin k → I, if copyPerm I k σ f = f then ∏ j, y (f j) else 0) =
      ∏ c : ReplicaCycles σ, ∑ a : I, y a ^ replicaCycleLength c := by
  classical
  let e := fixedCopyCycleEquiv I σ
  have hF (g : ReplicaCycles σ → I) :
      (∏ j : Fin k, y (g (replicaCycleOf σ j))) = ∏ c, y (g c) ^ replicaCycleLength c := by
    rw [← (Equiv.sigmaFiberEquiv (replicaCycleOf σ)).prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have h (j : {i : Fin k // replicaCycleOf σ i = c}) : y (g (replicaCycleOf σ j)) = y (g c) :=
      congrArg (y ∘ g) j.property
    change (∏ j : {i : Fin k // replicaCycleOf σ i = c}, y (g (replicaCycleOf σ j.val))) = _
    simp only [h, replicaCycleLength, Finset.prod_const, Finset.card_univ]
  calc
    _ = ∑ f : {f : Fin k → I // copyPerm I k σ f = f}, ∏ j, y (f.val j) := by
      have h :
          (∑ f ∈ Finset.univ.filter (fun g : Fin k → I ↦ copyPerm I k σ g = g), ∏ j, y (f j)) =
            ∑ f : {f : Fin k → I // copyPerm I k σ f = f}, ∏ j, y (f.val j) :=
        Finset.sum_subtype (Finset.univ.filter (fun g : Fin k → I ↦ copyPerm I k σ g = g))
          (p := fun f : Fin k → I ↦ copyPerm I k σ f = f)
          (fun f ↦ by simp) (fun f : Fin k → I ↦ ∏ j, y (f j))
      rw [Finset.sum_filter] at h
      exact h
    _ = ∑ g : ReplicaCycles σ → I, ∏ c, y (g c) ^ replicaCycleLength c := by
      refine Fintype.sum_equiv e _ _ fun f ↦ ?_
      exact hF (e f)
    _ = _ := (Fintype.prod_sum (fun (c : ReplicaCycles σ) (a : I) ↦ y a ^ replicaCycleLength c)).symm

open scoped Classical in
/-- The normalized Wishart character polynomial with the test written
as a product of power sums at the actual cycle lengths. -/
theorem wishartCharacter_cycleAlternant {D k : ℕ} (σ : Equiv.Perm (Fin k)) (y : Fin D → ℂ) :
    Partition.alternant (Partition.shiftedPart (0 : Fin D → ℕ)) y *
      (∏ c : ReplicaCycles σ, ∑ a : Fin D, y a ^ replicaCycleLength c) =
      ∑ l : IrrepLabel (Equiv.Perm (Fin k)), if HasRows D l then
        (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
          Partition.alternant (Partition.shiftedPart (part D l)) y else 0 := by
  rw [← fixedCopy_weighted_sum_eq_cycle_prod σ y]
  exact wishartPermutation_character_alternant σ y

/-- The replica trace is precisely the product of covariance power
traces, one for each cycle of the copy permutation. -/
theorem wishartPermutationTrace_eq_cycle_prod {D k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.IsHermitian) :
    wishartPermutationTrace σ A =
      ∏ c : ReplicaCycles σ, (A ^ replicaCycleLength c).trace.re := by
  let w := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  have hD := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hD
  have hDiag : U.valᴴ * A * U.val = Matrix.diagonal (fun j ↦ (w j : ℂ)) := hD
  rw [← wishartPermutationTrace_conjugate σ A U, hDiag, wishartPermutationTrace_diagonal,
    fixedCopy_weighted_sum_eq_cycle_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change w j ^ replicaCycleLength c = (((w j : ℝ) : ℂ) ^ replicaCycleLength c).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

open scoped MatrixOrder ComplexOrder in
/-- The manuscript's product of trace powers of the normalized native
internal dimer covariance has its exact Weyl sector expectation. -/
theorem normalizedWishart_internalTracePowers_integral {D b k : ℕ} (hb : 0 < b) (hD : 0 < D)
    (σ : Equiv.Perm (Fin k)) :
    (∫ x : QICLean.ComplexGaussian.Sample (Fin b × Fin D),
        (∏ c : ReplicaCycles σ, (normalizedGaussianWishart x ^ replicaCycleLength c).trace.re)
        ∂QICLean.ComplexGaussian.law (Fin b × Fin D)) =
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)), fixScalar b l *
        (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
        multiplicity (copyPerm (Fin D) k) l).re / ((b * D).ascFactorial k : ℝ) := by
  have hEq (x : QICLean.ComplexGaussian.Sample (Fin b × Fin D)) :
      (∏ c : ReplicaCycles σ, (normalizedGaussianWishart x ^ replicaCycleLength c).trace.re) =
        wishartPermutationTrace σ (normalizedGaussianWishart x) := by
    apply (wishartPermutationTrace_eq_cycle_prod σ _ ?_).symm
    have h := gaussianProbeMatrix_posSemidef x
    apply Matrix.PosSemidef.isHermitian
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg
  simp_rw [hEq]
  exact wishartPermutationTrace_sector_sum hb hD σ

#print axioms fixedCopy_weighted_sum_eq_cycle_prod
#print axioms wishartCharacter_cycleAlternant
#print axioms normalizedWishart_internalTracePowers_integral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

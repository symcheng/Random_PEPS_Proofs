import PEPSProofs.ReadoutSeedTripleModel
import PEPSProofs.ReadoutPurePathPositive

/-! The path coefficient identifies its two bond labels and retains the
three physical labels. No rank condition is imposed on the original
exterior register. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

abbrev SeedPathPhysical := Fin 2 × (Fin 2 × Fin 2)
abbrev SeedPathLeaf (D : ℕ) := Fin 2 × Fin D
abbrev SeedPathCenter (D : ℕ) := Fin 2 × (Fin D × Fin D)

def seedPathKernel {D : ℕ} {R : Type*} [DecidableEq R]
    (o : SeedPathPhysical × R) (u : SeedPathLeaf D × (SeedPathCenter D × SeedPathLeaf D)) (r : R) : ℂ :=
  if u.1 = (o.1.2.1, u.2.1.2.1) ∧ u.2.1.1 = o.1.1 ∧ u.2.2 = (o.1.2.2, u.2.1.2.2) ∧ r = o.2
  then 1 else 0

def bareSeedPathVector {D : ℕ}
    (x : EuclideanSpace ℂ (SeedPathLeaf D)) (y : EuclideanSpace ℂ (SeedPathCenter D))
    (z : EuclideanSpace ℂ (SeedPathLeaf D)) : EuclideanSpace ℂ SeedPathPhysical :=
  WithLp.toLp 2 fun o ↦ ∑ b : Fin D × Fin D, x (o.2.1, b.1) * y (o.1, b) * z (o.2.2, b.2)

section PureExterior

variable {D : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

private theorem seedPathKernel_pure_entry
    (ψ : EuclideanSpace ℂ (PUnit.{1} × (PUnit.{1} × (PUnit.{1} × R))))
    (x : EuclideanSpace ℂ (SeedPathLeaf D)) (y : EuclideanSpace ℂ (SeedPathCenter D))
    (z : EuclideanSpace ℂ (SeedPathLeaf D)) (o : SeedPathPhysical × R) :
    seedTripleVector ψ.ofLp seedPathKernel (seedPadding x) (seedPadding y) (seedPadding z) o =
      ψ (PUnit.unit, PUnit.unit, PUnit.unit, o.2) * bareSeedPathVector x y z o.1 := by
  simp only [seedTripleVector, PiLp.toLp_apply, bareSeedPathVector]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, seedPadding_apply]
  rw [Finset.sum_eq_single o.1.1]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_eq_single o.1.2.1]
    · rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single o.1.2.2]
        · rw [Finset.sum_eq_single b₂]
          · rw [Finset.sum_eq_single o.2]
            · simp only [seedPathKernel, and_self, ite_true, mul_one]
              ring
            · intro r _ hr; simp [seedPathKernel, hr]
            · simp
          · intro c _ hc; simp [seedPathKernel, hc]
          · simp
        · intro k _ hk; simp [seedPathKernel, hk]
        · simp
      · intro a _ ha; simp [seedPathKernel, ha]
      · simp
    · intro i _ hi; simp [seedPathKernel, hi]
    · simp
  · intro j _ hj; simp [seedPathKernel, hj]
  · simp

theorem seedPathKernel_pure_energy
    (ψ : EuclideanSpace ℂ (PUnit.{1} × (PUnit.{1} × (PUnit.{1} × R)))) (hψ : ‖ψ‖ = 1)
    (x : EuclideanSpace ℂ (SeedPathLeaf D)) (y : EuclideanSpace ℂ (SeedPathCenter D))
    (z : EuclideanSpace ℂ (SeedPathLeaf D)) :
    ‖seedTripleVector ψ.ofLp seedPathKernel (seedPadding x) (seedPadding y) (seedPadding z)‖ ^ 2 =
      ‖bareSeedPathVector x y z‖ ^ 2 := by
  have hw := congrArg (fun x : ℝ ↦ x ^ 2) hψ
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique, one_pow] at hw
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, seedPathKernel_pure_entry, norm_mul, mul_pow,
    ← Finset.sum_mul, hw, one_mul]

end PureExterior

end PEPSProofs.ReadoutBorn

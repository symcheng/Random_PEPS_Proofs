import PEPSProofs.ReadoutSeedCovariance

/-! Contracting a fixed unit exterior vector into one native Gaussian
tensor leaves a standard Gaussian on the remaining register. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E U : Type*} [Fintype E] [Fintype U] [DecidableEq E] [DecidableEq U]

def seedProductProjection (φ : EuclideanSpace ℂ E) : Matrix U (E × U) ℂ :=
  Matrix.of fun u x ↦ if x.2 = u then φ x.1 else 0

theorem seedProductProjection_apply (φ : EuclideanSpace ℂ E) (g : EuclideanSpace ℂ (E × U))
    (u : U) : ((seedProductProjection φ).toEuclideanLin g) u = ∑ e, φ e * g (e, u) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    seedProductProjection, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

theorem seedProductProjection_measurePreserving (φ : EuclideanSpace ℂ E) (hφ : ‖φ‖ = 1) :
    MeasurePreserving (seedProductProjection (U := U) φ).toEuclideanLin
      (stdGaussian (EuclideanSpace ℂ (E × U))) (stdGaussian (EuclideanSpace ℂ U)) := by
  apply seedCoisometry_measurePreserving
  ext u v
  simp only [seedProductProjection, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.of_apply]
  have hsum (e : E) :
      (∑ a : U, (if a = u then φ e else 0) * star (if a = v then φ e else 0)) =
        φ e * star (if u = v then φ e else 0) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [hsum]
  by_cases h : u = v
  · subst v
    simp only [ite_true, Matrix.one_apply_eq]
    have hg := congrArg (fun x : ℝ ↦ (x ^ 2 : ℝ)) hφ
    simp only [EuclideanSpace.norm_sq_eq, one_pow] at hg
    rw [← Complex.ofReal_one, ← hg, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Complex.sq_norm]
    exact Complex.mul_conj (φ e)
  · simp [h, Matrix.one_apply_ne h]

end PEPSProofs.ReadoutBorn

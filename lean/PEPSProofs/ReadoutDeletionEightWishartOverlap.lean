import PEPSProofs.ReadoutDeletionEightWishartWick
import QICLean.Representation.UnitaryTwirl

/-! Integration of unnormalized Gaussian covariance overlaps on the
Schur--Weyl sectors. -/

open MeasureTheory Matrix TensorPower PermutationRepresentation QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private abbrev WishartPair (D a b : ℕ) := Sample (Fin a × Fin D) × Sample (Fin b × Fin D)

private theorem wishart_overlap_trace_pow_expand {D a b : ℕ} (k : ℕ) (z : WishartPair D a b) :
    (gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace ^ k =
      ∑ x : Fin k → Fin D, ∑ y : Fin k → Fin D,
        tensorPow (gaussianProbeMatrix z.1) x y *
          tensorPow (gaussianProbeMatrix z.2) y x := by
  rw [← trace_tensorPow, tensorPow_mul]
  rfl

/-- Every integer power of the unnormalized native Gaussian covariance
overlap is integrable. -/
theorem gaussianProbeMatrix_overlap_pow_integrable {D a b : ℕ} (k : ℕ) :
    Integrable (fun z : WishartPair D a b ↦
      (gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace ^ k)
      ((law (Fin a × Fin D)).prod (law (Fin b × Fin D))) := by
  simp_rw [wishart_overlap_trace_pow_expand k]
  exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
    (gaussianProbeMatrix_tensorPow_integrable x y).mul_prod (gaussianProbeMatrix_tensorPow_integrable y x)

/-- The exact unnormalized Gaussian overlap moment on each Schur
sector. The columns of the two Gaussian covariance matrices are
independent. -/
theorem gaussianProbeMatrix_overlap_pow_integral {D a b : ℕ} (k : ℕ) :
    (∫ z : WishartPair D a b, (gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace ^ k
      ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D))) =
      ((a : ℂ)⁻¹) ^ k * ((b : ℂ)⁻¹) ^ k *
        ∑ l : IrrepLabel (Equiv.Perm (Fin k)),
          fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l) := by
  let φ := copyPerm (Fin D) k
  let M := groupAlgebraRep φ (fixSum a k)
  let N := groupAlgebraRep φ (fixSum b k)
  let μ := law (Fin a × Fin D)
  let ν := law (Fin b × Fin D)
  let F (x y : Fin k → Fin D) (z : WishartPair D a b) :=
    tensorPow (gaussianProbeMatrix z.1) x y * tensorPow (gaussianProbeMatrix z.2) y x
  have hInt (x y : Fin k → Fin D) : Integrable (F x y) (μ.prod ν) :=
    (gaussianProbeMatrix_tensorPow_integrable x y).mul_prod (gaussianProbeMatrix_tensorPow_integrable y x)
  have hEntry (x y : Fin k → Fin D) : (∫ z, F x y z ∂μ.prod ν) =
      ((a : ℂ)⁻¹) ^ k * ((b : ℂ)⁻¹) ^ k * (M x y * N y x) := by
    change (∫ z : WishartPair D a b,
        tensorPow (gaussianProbeMatrix z.1) x y * tensorPow (gaussianProbeMatrix z.2) y x ∂μ.prod ν) = _
    calc
      _ = (∫ z, tensorPow (gaussianProbeMatrix z) x y ∂μ) *
          (∫ z, tensorPow (gaussianProbeMatrix z) y x ∂ν) :=
        integral_prod_mul (fun z ↦ tensorPow (gaussianProbeMatrix z) x y)
          (fun z ↦ tensorPow (gaussianProbeMatrix z) y x)
      _ = _ := by
        rw [gaussianProbeMatrix_tensorPow_integral, gaussianProbeMatrix_tensorPow_integral]
        unfold M N φ
        ac_rfl
  have hTrace := wishart_fixSum_product_trace D a b k
  rw [map_mul] at hTrace
  change (M * N).trace = _ at hTrace
  calc
    _ = ∫ z, ∑ x, ∑ y, F x y z ∂μ.prod ν :=
      integral_congr_ae (ae_of_all _ (wishart_overlap_trace_pow_expand k))
    _ = ∑ x, ∑ y, ∫ z, F x y z ∂μ.prod ν := by
      rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hInt x y)]
      exact Finset.sum_congr rfl fun x _ ↦ integral_finsetSum _ fun y _ ↦ hInt x y
    _ = _ := by
      simp_rw [hEntry, ← Finset.mul_sum, ← hTrace]
      rfl

end PEPSProofs.ReadoutBorn

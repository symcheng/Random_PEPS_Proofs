import PEPSProofs.ReadoutWickPermutation
import PEPSProofs.GaussianLogProbe
import PEPSProofs.ReadoutDeletionEightSchurTrace
import QICLean.Representation.TensorPowerRpow

/-! Positive tensor moments of the native complex Gaussian covariance. -/

open MeasureTheory Matrix TensorPower PermutationRepresentation QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem wishart_tensorPow_expand {I : Type*} [Fintype I] [DecidableEq I] {a k : ℕ}
    (x y : Fin k → I) (z : Sample (Fin a × I)) :
    tensorPow (gaussianProbeMatrix z) x y =
      ((a : ℂ)⁻¹) ^ k * ∑ s : Fin k → Fin a,
        ∏ j, coordinate (s j, x j) z * conj (coordinate (s j, y j) z) := by
  simp only [tensorPow_apply, gaussianProbeMatrix_apply, gaussianSiteEntry, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]

/-- Every entry of a finite Wick tensor moment of the native sample
covariance is integrable. -/
theorem gaussianProbeMatrix_tensorPow_integrable {I : Type*} [Fintype I] [DecidableEq I] {a k : ℕ}
    (x y : Fin k → I) :
    Integrable (fun z ↦ tensorPow (gaussianProbeMatrix z) x y) (law (Fin a × I)) := by
  simp_rw [wishart_tensorPow_expand]
  exact (integrable_finsetSum _ fun s _ ↦
    wickCoordinate_permutation_integrable (fun j ↦ (s j, x j)) (fun j ↦ (s j, y j))).const_mul _

private theorem wishartWick_fixedColumns {a D k : ℕ} (x y : Fin k → Fin D)
    (π : Equiv.Perm (Fin k)) :
    (∑ s : Fin k → Fin a, if ∀ j, (s (π j), y (π j)) = (s j, x j) then (1 : ℂ) else 0) =
      (fixCount a π : ℂ) * permOp (copyPerm (Fin D) k) π⁻¹ x y := by
  rw [permOp_apply_apply]
  have hY : copyPerm (Fin D) k π⁻¹ y = x ↔ ∀ j, y (π j) = x j := by
    rw [funext_iff]
    simp only [copyPerm_apply, inv_inv]
  simp only [hY]
  by_cases h : ∀ j, y (π j) = x j
  · have hPair (s : Fin k → Fin a) : (∀ j, (s (π j), y (π j)) = (s j, x j)) ↔ s ∘ π = s := by
      simp only [Prod.mk.injEq, h, and_true, funext_iff, Function.comp_apply]
    simp_rw [hPair]
    rw [Finset.sum_boole]
    simp only [ite_eq_left h, mul_one, fixCount]
  · have hnone (s : Fin k → Fin a) : ¬ ∀ j, (s (π j), y (π j)) = (s j, x j) :=
      fun h' ↦ h (fun j ↦ (Prod.mk.inj (h' j)).2)
    simp only [ite_eq_right h, ite_eq_right (hnone _), Finset.sum_const_zero, mul_zero]

private theorem fixCount_inv_readout {a k : ℕ} (π : Equiv.Perm (Fin k)) :
    fixCount a π⁻¹ = fixCount a π := by
  unfold fixCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Function.comp_apply]
  constructor
  · intro h j
    simpa using (h (π j)).symm
  · intro h j
    simpa using (h (π⁻¹ j)).symm

/-- Wick's formula for the actual sample covariance tensor powers,
expressed as the fixed-point sum of its column index. -/
theorem gaussianProbeMatrix_tensorPow_integral {a D k : ℕ} (x y : Fin k → Fin D) :
    (∫ z, tensorPow (gaussianProbeMatrix z) x y ∂law (Fin a × Fin D)) =
      ((a : ℂ)⁻¹) ^ k * (groupAlgebraRep (copyPerm (Fin D) k) (fixSum a k)) x y := by
  simp_rw [wishart_tensorPow_expand]
  rw [integral_const_mul, integral_finsetSum _ (fun s _ ↦
    wickCoordinate_permutation_integrable (fun j ↦ (s j, x j)) (fun j ↦ (s j, y j)))]
  simp_rw [wickCoordinate_permutation_moment]
  rw [Finset.sum_comm]
  have hW :
      (∑ π : Equiv.Perm (Fin k), ∑ s : Fin k → Fin a,
        if ∀ j, (s (π j), y (π j)) = (s j, x j) then (1 : ℂ) else 0) =
      ∑ π : Equiv.Perm (Fin k),
        (fixCount a π : ℂ) * permOp (copyPerm (Fin D) k) π⁻¹ x y :=
    Finset.sum_congr rfl fun π _ ↦ wishartWick_fixedColumns x y π
  congr 1
  refine Eq.trans ?_ (hW.trans ?_)
  · refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> rfl
  · rw [← (Equiv.inv (Equiv.Perm (Fin k))).sum_comp]
    simp only [Equiv.inv_apply, inv_inv, fixCount_inv_readout, fixSum, map_sum, map_smul,
      Matrix.sum_apply, Matrix.smul_apply, groupAlgebraRep_single, one_smul, smul_eq_mul]
    · simp

end PEPSProofs.ReadoutBorn

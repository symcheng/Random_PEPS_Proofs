import PEPSProofs.ReadoutWickEightJucysStep
import PEPSProofs.ReadoutWickEightIntegerRows

/-! Apply the Jucys–Murphy recursion to the manuscript's exact row numerators. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- Start from the site weight on the allowed spins and from zero elsewhere. The
seven ambient factors at base `6 ^ i` give the exact integer row numerator. -/
theorem wickJucysConvolution_eq_rowNumerator (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin) :
    wickJucysConvolution (Function.Embedding.refl (Fin 8)) (6 ^ i)
      (fun t ↦ if t ∈ wickEightSpinStates then 2 ^ (7 - wickSpinLength t) * u t ^ (4 - i) else 0) s =
        wickEightSixRowNumerator u i s := by
  rw [wickJucysConvolution_eight]
  unfold wickEightSixRowNumerator
  simp_rw [← pow_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun t ↦ t ∈ wickEightSpinStates) = wickEightSpinStates := by simp
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

end PEPSProofs.ReadoutBorn

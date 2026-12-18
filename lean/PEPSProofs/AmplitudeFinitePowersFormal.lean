import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.Ring

/-! Formal logarithms for the patch variables and the weight variable in `amp:thm:finitepowers`. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem derivative_logOf_mul {Z : R⟦X⟧} (hZ : constantCoeff Z = 1) :
    d⁄dX (logOf Z) * Z = d⁄dX Z := by
  have hs : HasSubst (Z - 1) := HasSubst.of_constantCoeff_zero' (by simp [hZ])
  have h := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := R))
  rw [map_mul, map_add, map_one, substAlgHom_X, add_sub_cancel] at h
  rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero,
    mul_right_comm, ← coe_substAlgHom hs, h, one_mul]

theorem logOf_product {Z W : R⟦X⟧} (hZ : constantCoeff Z = 1) (hW : constantCoeff W = 1) :
    logOf (Z * W) = logOf Z + logOf W := by
  have hc : constantCoeff (Z * W) = 1 := by rw [map_mul, hZ, hW, one_mul]
  let : HasUniqueDiv R := .of_module_rat R
  refine derivative.ext ?_ ?_
  · have hu : IsUnit (Z * W) := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
    apply hu.mul_left_inj.mp
    rw [derivative_logOf_mul hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      ← derivative_logOf_mul hZ, ← derivative_logOf_mul hW]
    ring
  · rw [constantCoeff_logOf hc, map_add, constantCoeff_logOf hZ, constantCoeff_logOf hW,
      add_zero]

theorem map_logOf (φ : R →+* S) {Z : R⟦X⟧} (hZ : constantCoeff Z = 1) :
    PowerSeries.map φ (logOf Z) = logOf (PowerSeries.map φ Z) := by
  have hs : HasSubst (Z - 1) := HasSubst.of_constantCoeff_zero' (by simp [hZ])
  refine (map_subst hs (h := φ) (log R)).trans ?_
  change ((PowerSeries.map φ) (log R)).subst (PowerSeries.map φ (Z - 1)) =
    logOf (PowerSeries.map φ Z)
  rw [map_log, map_sub, map_one, logOf_eq]

end PEPSProofs.AmplitudeFinitePowers

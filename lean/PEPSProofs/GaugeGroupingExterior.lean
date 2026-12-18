import QICLean.Algebra.FiniteKroneckerOrder

/-! Local boundary comparisons compose under a positive contraction of the exterior. -/

open scoped BigOperators ComplexOrder MatrixOrder

namespace PEPSProofs.GaugeGrouping

variable {g : ℕ} {I : Fin g → Type*} [∀ i, Fintype (I i)]

/-- The factor two in each boundary Gram comparison multiplies under any positive exterior
functional. This applies to every exterior tensor simultaneously. -/
theorem re_finKronecker_le_of_local_gram_comp
    (C R : (i : Fin g) → Matrix (I i) (I i) ℂ)
    (hC : ∀ i, (C i).PosSemidef) (hcomp : ∀ i, (2 : ℂ) • C i ≤ R i)
    (Φ : Matrix ((i : Fin g) → I i) ((i : Fin g) → I i) ℂ →ₚ[ℂ] ℂ) :
    (Φ (Matrix.finKronecker C)).re ≤ (Φ (Matrix.finKronecker R)).re / 2 ^ g := by
  have hscaled (i : Fin g) : ((2 : ℂ) • C i).PosSemidef :=
    (hC i).smul (by norm_num [Complex.le_def])
  have hmon := Matrix.finKronecker_mono (fun i ↦ (2 : ℂ) • C i) R hscaled hcomp
  have hmul :
      Matrix.finKronecker (fun i ↦ (2 : ℂ) • C i) = (2 : ℂ) ^ g • Matrix.finKronecker C := by
    ext x y
    simp only [Matrix.finKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hmul] at hmon
  have hΦ := (Complex.le_def.mp (OrderHomClass.monotone Φ hmon)).1
  rw [map_smul, smul_eq_mul] at hΦ
  have hscalar : (2 : ℂ) ^ g = (((2 : ℝ) ^ g : ℝ) : ℂ) := by
    norm_cast
  rw [hscalar, Complex.re_ofReal_mul] at hΦ
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ g)).mpr
  simpa only [mul_comm] using hΦ

/-- When the recorded norm is dominated by the real absolute grouped sum, the total number
of good rectangles bounds the average sign. -/
theorem sign_le_of_exterior_gram_comp
    (C R : (i : Fin g) → Matrix (I i) (I i) ℂ)
    (hC : ∀ i, (C i).PosSemidef) (hcomp : ∀ i, (2 : ℂ) • C i ≤ R i)
    (Φ : Matrix ((i : Fin g) → I i) ((i : Fin g) → I i) ℂ →ₚ[ℂ] ℂ)
    {totalAbs : ℝ} (hpos : 0 < totalAbs) (hrecord : (Φ (Matrix.finKronecker R)).re ≤ totalAbs) :
    (Φ (Matrix.finKronecker C)).re / totalAbs ≤ ((2 : ℝ) ^ g)⁻¹ := by
  have hmon := re_finKronecker_le_of_local_gram_comp C R hC hcomp Φ
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ (Φ (Matrix.finKronecker R)).re / 2 ^ g := hmon
    _ ≤ totalAbs / 2 ^ g := div_le_div_of_nonneg_right hrecord (by positivity)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

end PEPSProofs.GaugeGrouping

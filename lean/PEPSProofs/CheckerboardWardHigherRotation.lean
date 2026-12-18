import PEPSProofs.CheckerboardWardHigherPurity
import PEPSProofs.CheckerboardWardRotationBound
import PEPSProofs.CheckerboardSpectatorBound

/-! The physical white-site purity bounds for six virtual dimensions and
at least three physical rows. The signal may depend on the same input
as the density. Both moments use one four-copy estimate. -/

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn
namespace HigherWard

variable {L : Type*} [Fintype L] [DecidableEq L] {p : ℕ}
  (J : Finset L) (S N : Op L p)

theorem spin_density (hs : S.PosSemidef) (ht : S.trace = 1) (U : Rotations L p) :
    (cbWardSpin U S).PosSemidef ∧ (cbWardSpin U S).trace = 1 := by
  constructor
  · let K := rectKronecker fun l ↦ (U l : Matrix (White p) (White p) ℂ)
    have he : cbWardSpin U S = Kᴴ * S * K := by
      unfold K
      rw [cbWardSpin, Matrix.rectKronecker_conjTranspose]
      rfl
    rw [he]
    exact hs.conjTranspose_mul_mul_same K
  · rw [cbWardSpin, Matrix.trace_mul_cycle, Matrix.rectKronecker_mul]
    simp only [show ∀ l, (U l).val * star (U l).val = 1 from fun l ↦ (U l).property.2,
      rectKronecker_one, Matrix.one_mul, ht]

/-- Partial trace preserves positivity and trace one. -/
theorem purity_range (hs : S.PosSemidef) (ht : S.trace = 1) (U : Rotations L p) :
    cbWardWhitePurity S U ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hb⟩ := spin_density S hs ht U
  have hpos : (cbWardReduced (cbWardSpin U S)).PosSemidef :=
    (ha.submatrix (cbWardRegisters L p).symm).partialTraceRight
  have htr : (cbWardReduced (cbWardSpin U S)).trace = 1 := by
    rw [cbWardReduced, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv, hb]
  have h := (Real.sqrt_le_iff.mp (checkerboard_sqrt_frobeniusNormSq_le_trace _ hpos)).2
  rw [htr, Complex.one_re, one_pow] at h
  exact ⟨sq_nonneg _, h⟩

/-- The projection preserves the error simultaneously for all rotations.
No local trace-zero condition is required of the original signal. -/
theorem rotation_first (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (ht : S.trace = 1) (hn : N.IsHermitian) :
    let μ := cbWardHaar L (White p)
    let H := cbWardWhitePurity S
    let X := cbWardWhiteError J N
    (∫ U, H U * X U ∂μ) ≤ 1 / 8 * ∫ U, X U ∂μ := by
  obtain ⟨M, hm, hz, he⟩ := cbWard_project_energy J hn
  have h := (haar_first_moment J S M hp hL hs ht hm hz).2.2
  simp only [cbWard_rawX_eq J (cbWard_spin_hermitian _ hm), ← he, densityTest,
    cbWard_density_eq (cbWard_spin_hermitian _ hs.isHermitian),
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- Pointwise domination of the square replaces a six-copy twirl. -/
theorem rotation_bound (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (ht : S.trace = 1) (hn : N.IsHermitian) :
    let μ := cbWardHaar L (White p)
    let H := cbWardWhitePurity S
    let X := cbWardWhiteError J N
    (∫ U, H U * X U ∂μ) ≤ 1 / 8 * ∫ U, X U ∂μ ∧
    (∫ U, H U ^ 2 * X U ∂μ) ≤ 1 / 8 * ∫ U, X U ∂μ := by
  intro μ H X
  have h := rotation_first J S N hp hL hs ht hn
  obtain ⟨hi, hj⟩ := cbWard_white_mixed_integrable J S N
  refine ⟨h, le_trans (integral_mono hj hi ?_) h⟩
  intro U
  have hu := purity_range S hs ht U
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hu.1 hu.2 (by decide : (2 : ℕ) ≠ 0))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Both moments of the physical purity, with an arbitrary common weight
and finitely many Hermitian spectator coefficients. -/
theorem summed_rotation {I : Type*} [Fintype I] (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (ht : S.trace = 1)
    (M : I → Op L p) (hm : ∀ i, (M i).IsHermitian) {w : ℝ} (hw : 0 ≤ w) :
    let μ := cbWardHaar L (White p)
    let H := cbWardWhitePurity S
    let X := fun U ↦ w * ∑ i, cbWardWhiteError J (M i) U
    (∫ U, H U * X U ∂μ) ≤ 1 / 8 * ∫ U, X U ∂μ ∧
    (∫ U, H U ^ 2 * X U ∂μ) ≤ 1 / 8 * ∫ U, X U ∂μ := by
  exact cbWard_summed_moments J S M hw fun i ↦ rotation_bound J S (M i) hp hL hs ht (hm i)

end HigherWard

end PEPSProofs.ReadoutBorn

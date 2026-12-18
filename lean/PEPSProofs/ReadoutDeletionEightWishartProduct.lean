import PEPSProofs.ReadoutDeletionEightWishartPairBeta

/-! Exact relation between the two-matrix Gaussian product in the
dimer estimate and its radial and angular factors. -/

open QICLean.ComplexGaussian
open scoped Matrix BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def gaussianDimerMatrix {I : Type*} [Fintype I] {p : ℕ} (x : Sample (Fin p × I)) :
    Matrix I (Fin p) ℂ := fun i j ↦ coordinate (j, i) x

/-- The trace-one normalized radial factor is the raw covariance trace
divided by the dimension of its virtual index. -/
def gaussianWishartRadial {I : Type*} [Fintype I] {p : ℕ} (x : Sample (Fin p × I)) : ℝ :=
  (gaussianProbeMatrix x).trace.re / (Fintype.card I : ℝ)

/-- The unit-mean Frobenius weight of the rectangular two-Gaussian
matrix product. -/
def gaussianDimerFrobenius {I : Type*} [Fintype I] [DecidableEq I] {a b : ℕ}
    (x : Sample (Fin a × I)) (y : Sample (Fin b × I)) : ℝ :=
  let H := (gaussianDimerMatrix x)ᴴ * gaussianDimerMatrix y
  (∑ i, ∑ j, Complex.normSq (H i j)) / ((a : ℝ) * (b : ℝ) * (Fintype.card I : ℝ))

private theorem gaussianProbeMatrix_eq_dimerMatrix {I : Type*} [Fintype I] {p : ℕ}
    (x : Sample (Fin p × I)) :
    gaussianProbeMatrix x = (p : ℝ)⁻¹ • (gaussianDimerMatrix x * (gaussianDimerMatrix x)ᴴ) := by
  ext i j
  simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, gaussianDimerMatrix, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

private theorem gaussianDimer_product_trace {I : Type*} [Fintype I] {a b : ℕ}
    (x : Sample (Fin a × I)) (y : Sample (Fin b × I)) :
    ((gaussianDimerMatrix x * (gaussianDimerMatrix x)ᴴ) *
      (gaussianDimerMatrix y * (gaussianDimerMatrix y)ᴴ)).trace.re =
      ∑ i, ∑ j, Complex.normSq (((gaussianDimerMatrix x)ᴴ * gaussianDimerMatrix y) i j) := by
  let A := gaussianDimerMatrix x
  let B := gaussianDimerMatrix y
  let H := Aᴴ * B
  have hProd : (A * Aᴴ * (B * Bᴴ)).trace = (H * Hᴴ).trace := by
    rw [show A * Aᴴ * (B * Bᴴ) = A * (Aᴴ * (B * Bᴴ)) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hProd, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, H, A, B]

/-- At positive covariance traces, the actual Gaussian dimer weight is
the product of its two radial factors and the normalized Wishart angle. -/
theorem gaussianDimerFrobenius_eq_radial_mul_angular {I : Type*} [Fintype I] [DecidableEq I] {a b : ℕ}
    (x : Sample (Fin a × I)) (y : Sample (Fin b × I))
    (ha : 0 < a) (hb : 0 < b) (hI : 0 < Fintype.card I)
    (hx : 0 < (gaussianProbeMatrix x).trace.re) (hy : 0 < (gaussianProbeMatrix y).trace.re) :
    gaussianDimerFrobenius x y =
      gaussianWishartRadial x * gaussianWishartRadial y * gaussianWishartAngular x y := by
  let d : ℝ := Fintype.card I
  let u := (gaussianProbeMatrix x).trace.re
  let v := (gaussianProbeMatrix y).trace.re
  let T := ∑ i, ∑ j, Complex.normSq (((gaussianDimerMatrix x)ᴴ * gaussianDimerMatrix y) i j)
  have hd : 0 < d := by unfold d; exact_mod_cast hI
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hu : 0 < u := hx
  have hv : 0 < v := hy
  have hProd : (gaussianProbeMatrix x * gaussianProbeMatrix y).trace.re = ((a : ℝ)⁻¹ * (b : ℝ)⁻¹) * T := by
    rw [gaussianProbeMatrix_eq_dimerMatrix x, gaussianProbeMatrix_eq_dimerMatrix y,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, gaussianDimer_product_trace]
  unfold gaussianWishartRadial gaussianWishartAngular gaussianWishartNormalizedProbe
    gaussianProbeTrace normalizedGaussianWishart
  rw [Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hProd]
  change T / ((a : ℝ) * (b : ℝ) * d) =
    u / d * (v / d) * (d * (u⁻¹ * (((a : ℝ)⁻¹ * (b : ℝ)⁻¹) * T) / v))
  field_simp [ha'.ne', hb'.ne', hd.ne', hu.ne', hv.ne']

end PEPSProofs.ReadoutBorn

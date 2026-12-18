import PEPSProofs.ReadoutDeletionEightRadial
import PEPSProofs.ReadoutDeletionEightWishartProduct

/-! Radial independence for the actual circular complex Gaussian arrays
and their trace-normalized Wishart matrices. -/

open MeasureTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ENNReal Matrix BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Gaussian scale and any measurable angular test factor for the
original circular complex samples. -/
theorem gaussianLaw_radial_angular_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : ℝ → ℝ≥0∞) (a : Sample ι → ℝ≥0∞) (hf : Measurable f) (ha : Measurable a)
    (hScale : ∀ r : ℝ, 0 < r → ∀ y, a (r • y) = a y) :
    (∫⁻ y, f ‖y‖ * a y ∂law ι) = (∫⁻ y, f ‖y‖ ∂law ι) * ∫⁻ y, a y ∂law ι := by
  let e : Sample ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι := sampleEquiv
  let b := fun y ↦ a (e.symm y)
  have hb : Measurable b := ha.comp e.symm.continuous.measurable
  have hR : Measurable (fun y : EuclideanSpace ℂ ι ↦ f ‖y‖) := hf.comp continuous_norm.measurable
  have hScale' (r : ℝ) (hr : 0 < r) (y : EuclideanSpace ℂ ι) : b (r • y) = b y := by
    simp only [b, LinearIsometryEquiv.map_smul, hScale r hr]
  let i : ι := Classical.choice ‹Nonempty ι›
  let x : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
  have hx : ‖x‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).norm_eq_one i
  have hP : MeasurePreserving e (law ι) (ProbabilityTheory.stdGaussian (EuclideanSpace ℂ ι)) :=
    ⟨e.continuous.measurable, law_map_sampleEquiv⟩
  have h := stdGaussian_radial_angular_lintegral hx f b hf hb hScale'
  rw [← hP.lintegral_comp (f := fun y ↦ f ‖y‖ * b y) (hR.mul hb),
    ← hP.lintegral_comp hR, ← hP.lintegral_comp hb] at h
  simpa only [b, e.norm_map, LinearIsometryEquiv.symm_apply_apply] using h

private theorem gaussianProbeMatrix_real_smul {I : Type*} [Fintype I] {p : ℕ}
    (r : ℝ) (y : Sample (Fin p × I)) :
    gaussianProbeMatrix (r • y) = (r ^ 2) • gaussianProbeMatrix y := by
  have hc (i : Fin p × I) : coordinate i (r • y) = (r : ℂ) * coordinate i y := by
    simp only [coordinate_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  ext i j
  simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, hc, map_mul, Complex.conj_ofReal,
    Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem gaussianProbeTrace_real_smul {I : Type*} [Fintype I] {p : ℕ}
    (A : Matrix I I ℂ) (r : ℝ) (y : Sample (Fin p × I)) :
    gaussianProbeTrace A (r • y) = r ^ 2 * gaussianProbeTrace A y := by
  simp only [gaussianProbeTrace, gaussianProbeMatrix_real_smul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]

/-- The normalized Wishart matrix depends only on the direction of the
native circular Gaussian sample. -/
theorem normalizedGaussianWishart_real_smul {I : Type*} [Fintype I] {p : ℕ}
    {r : ℝ} (hr : r ≠ 0) (y : Sample (Fin p × I)) :
    normalizedGaussianWishart (r • y) = normalizedGaussianWishart y := by
  rw [normalizedGaussianWishart, gaussianProbeMatrix_real_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul, normalizedGaussianWishart]

/-- The variance-normalized scalar covariance weight is a function
only of the Gaussian radius. -/
theorem gaussianWishartRadial_eq_norm_sq {I : Type*} [Fintype I] {p : ℕ}
    (x : Sample (Fin p × I)) :
    gaussianWishartRadial x = ‖x‖ ^ 2 / (2 * p * Fintype.card I) := by
  rw [gaussianWishartRadial, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag, gaussianColumnMean, gaussianColumnEnergy]
  simp_rw [norm_coordinate_sq]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type (f := fun i ↦ ‖x i‖ ^ 2)]
  simp_rw [← Finset.sum_div, Fintype.sum_prod_type (f := fun i : Fin p × I ↦ _),
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin p)))]
  simp only [gaussianArrayColumns, div_div]

/-- The angular Gaussian dimer factor is invariant under rescaling
either of its two inputs. -/
theorem gaussianWishartAngular_real_smul {I : Type*} [Fintype I] [DecidableEq I] {a b : ℕ}
    {r : ℝ} (hr : r ≠ 0) (x : Sample (Fin a × I)) (y : Sample (Fin b × I)) :
    gaussianWishartAngular (r • x) y = gaussianWishartAngular x y ∧
      gaussianWishartAngular x (r • y) = gaussianWishartAngular x y := by
  constructor
  · simp only [gaussianWishartAngular, normalizedGaussianWishart_real_smul hr]
  · simp only [gaussianWishartAngular, gaussianWishartNormalizedProbe, gaussianProbeTrace_real_smul,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

/-- For two independent Gaussian arrays, the angular factor separates
from independent radial tests on the two inputs. -/
theorem gaussianLaw_prod_radial_angular_lintegral
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (f g : ℝ → ℝ≥0∞) (A : Sample ι × Sample κ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hA : Measurable A)
    (hLeft : ∀ r : ℝ, 0 < r → ∀ x y, A (r • x, y) = A (x, y))
    (hRight : ∀ r : ℝ, 0 < r → ∀ x y, A (x, r • y) = A (x, y)) :
    (∫⁻ z, f ‖z.1‖ * g ‖z.2‖ * A z ∂(law ι).prod (law κ)) =
      (∫⁻ x, f ‖x‖ ∂law ι) * (∫⁻ y, g ‖y‖ ∂law κ) *
        ∫⁻ z, A z ∂(law ι).prod (law κ) := by
  let μ := law ι
  let ν := law κ
  let b (x : Sample ι) := f ‖x‖
  let c (y : Sample κ) := g ‖y‖
  let T := fun z : Sample ι × Sample κ ↦ b z.1 * c z.2 * A z
  have hb : Measurable b := hf.comp continuous_norm.measurable
  have hc : Measurable c := hg.comp continuous_norm.measurable
  have hT : Measurable T := ((hb.comp measurable_fst).mul (hc.comp measurable_snd)).mul hA
  have hAr (x : Sample ι) : Measurable (fun y : Sample κ ↦ A (x, y)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have data (x : Sample ι) :
      ∫⁻ y, T (x, y) ∂ν = b x * (∫⁻ y, c y ∂ν) * ∫⁻ y, A (x, y) ∂ν := by
    simp only [T, mul_assoc]
    rw [lintegral_const_mul (f := fun y ↦ c y * A (x, y)) _ (hc.mul (hAr x)),
      gaussianLaw_radial_angular_lintegral g _ hg (hAr x)
        (fun r hr y ↦ hRight r hr x y)]
  let d (x : Sample ι) := ∫⁻ y, A (x, y) ∂ν
  have hd : Measurable d := hA.lintegral_prod_right'
  have hD (r : ℝ) (hr : 0 < r) (x : Sample ι) : d (r • x) = d x :=
    lintegral_congr (fun y ↦ hLeft r hr x y)
  calc
    _ = ∫⁻ x, ∫⁻ y, T (x, y) ∂ν ∂μ := lintegral_prod T hT.aemeasurable
    _ = ∫⁻ x, (∫⁻ y, c y ∂ν) * (b x * d x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [data, mul_left_comm, mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul (f := fun x ↦ b x * d x) _ (hb.mul hd),
        gaussianLaw_radial_angular_lintegral f d hf hd hD]
      rw [lintegral_prod A hA.aemeasurable]
      ac_rfl

end PEPSProofs.ReadoutBorn

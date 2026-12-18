import PEPSProofs.AmplitudeFinitePowersSitePair

/-! Angular test functions for projection from raw to singleton-normalized Gaussian coefficients. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian ReadoutBorn
open scoped Matrix ComplexOrder ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem row_integrable (i j : I) :
    Integrable (fun x : Row I ↦ gaussianProbeMatrix x i j) (law (Fin 1 × I)) := by
  simp_rw [row_gram]
  exact (memLp_coordinate_mul_conj _ _).integrable (by norm_num)

theorem trace_mean :
    (∫ x : Row I, (gaussianProbeMatrix x).trace ∂law (Fin 1 × I)) = (Fintype.card I : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum _ fun i _ ↦ row_integrable i i]
  simp [row_gram, integral_coordinate_mul_conj, delta]

omit [DecidableEq I] in
theorem gram_entry_bound (x : Row I) (i j : I) :
    ‖gaussianProbeMatrix x i j‖ ≤ (gaussianProbeMatrix x).trace.re := by
  have he (k : I) : (gaussianProbeMatrix x k k).re = ‖coordinate (0, k) x‖ ^ 2 := by
    rw [row_gram, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hd (k : I) : ‖coordinate (0, k) x‖ ^ 2 ≤ (gaussianProbeMatrix x).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, he]
    exact Finset.single_le_sum (f := fun l ↦ ‖coordinate (0, l) x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [row_gram, norm_mul, RCLike.norm_conj]
  nlinarith [hd i, hd j, sq_nonneg (‖coordinate (0, i) x‖ - ‖coordinate (0, j) x‖)]

structure Angular (f : Row I → ℂ) : Prop where
  measurable : Measurable f
  invariant : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x
  bounded : ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c

omit [DecidableEq I] in
theorem Angular.const (z : ℂ) : Angular (fun _ : Row I ↦ z) := by
  exact ⟨measurable_const, fun _ _ _ ↦ rfl, ‖z‖, fun _ ↦ le_rfl⟩

omit [DecidableEq I] in
theorem Angular.mul {f g : Row I → ℂ} (hf : Angular f) (hg : Angular g) :
    Angular (fun x ↦ f x * g x) := by
  obtain ⟨c, hc⟩ := hf.bounded
  obtain ⟨d, hd⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable, fun r hr x ↦ by rw [hf.invariant r hr, hg.invariant r hr],
    c * d, fun x ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hc x))

omit [DecidableEq I] in
theorem Angular.integrable_mul {f g : Row I → ℂ} (hf : Angular f)
    (hg : Integrable g (law (Fin 1 × I))) :
    Integrable (fun x ↦ f x * g x) (law (Fin 1 × I)) := by
  obtain ⟨_, h⟩ := hf.bounded
  exact hg.bdd_mul hf.measurable.aestronglyMeasurable (Eventually.of_forall h)

theorem angular_fluctuation (i j : I) : Angular (fun x ↦ fluctuation x i j) := by
  simp only [fluctuation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨(measurable_const.mul (measurable_direction i j)).sub measurable_const,
    fun r hr x ↦ by rw [normalizedGaussianWishart_real_smul hr.ne'],
    ‖(Fintype.card I : ℂ)‖ + ‖(1 : Matrix I I ℂ) i j‖, fun x ↦ ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [normalizedGaussianWishart, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg ((norm_nonneg _).trans (gram_entry_bound x i j))]
  exact (mul_le_mul_of_nonneg_left (gram_entry_bound x i j)
    (inv_nonneg.mpr ((norm_nonneg _).trans (gram_entry_bound x i j)))).trans inv_mul_le_one

variable [Nonempty I]

theorem project_entry {f : Row I → ℂ} (hf : Angular f) (i j : I) :
    (∫ x, f x * gaussianProbeMatrix x i j ∂law (Fin 1 × I)) =
      (Fintype.card I : ℂ) * ∫ x, f x * normalizedGaussianWishart x i j ∂law (Fin 1 × I) := by
  obtain ⟨_, he⟩ := angular_integral 1 (hf.measurable.mul (measurable_direction i j))
    (hf.integrable_mul (row_integrable i j))
    (fun r hr x ↦ by simp only [Pi.mul_apply, hf.invariant r hr, normalizedGaussianWishart_real_smul hr.ne']) (by
      filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := I) one_pos] with x hx
      simp only [Pi.mul_apply, pow_one]
      rw [mul_left_comm, rescale_direction hx])
  simpa only [Pi.mul_apply, pow_one, trace_mean] using he

structure Matched {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℂ) : Prop where
  left : Integrable f μ
  right : Integrable g μ
  eq : (∫ x, f x ∂μ) = ∫ x, g x ∂μ

theorem project_centered {f : Row I → ℂ} (hf : Angular f) (i j : I) :
    Matched (law (Fin 1 × I)) (fun x ↦ f x * (gaussianProbeMatrix x - 1) i j)
      (fun x ↦ f x * fluctuation x i j) := by
  refine ⟨hf.integrable_mul ((row_integrable i j).sub (integrable_const _)),
    hf.integrable_mul (fluctuation_mean i j).1, ?_⟩
  have hi := hf.integrable_mul (integrable_const ((1 : Matrix I I ℂ) i j))
  have he (x : Row I) : f x * fluctuation x i j =
      (Fintype.card I : ℂ) * (f x * normalizedGaussianWishart x i j) - f x * (1 : Matrix I I ℂ) i j := by
    rw [fluctuation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, mul_left_comm]
  simp_rw [he, Matrix.sub_apply, mul_sub]
  rw [integral_sub (hf.integrable_mul (row_integrable i j)) hi,
    integral_sub ((hf.integrable_mul (direction_mean i j).1).const_mul _) hi,
    integral_const_mul, project_entry hf]

end PEPSProofs.AmplitudeFinitePowers

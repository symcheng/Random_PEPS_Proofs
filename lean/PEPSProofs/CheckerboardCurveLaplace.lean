import PEPSProofs.CheckerboardCurveCenter

/-! Signed Laplace expansion of the row Hessian. Each of the three
terms is absolutely integrable on the product space. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem cbCurve_laplace_power (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(x * t))) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-(x * t))) =
      n.factorial / x ^ (n + 1) := by
  constructor
  · simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith) zero_lt_one hx
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hx
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
    div_pow, one_pow, div_eq_mul_inv, one_mul, mul_one, inv_pow, mul_comm] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

def cbCurveLaplace (μ : Measure Ω) (r c : Ω → ℝ) (n : ℕ) (t : ℝ) :=
  t ^ n * ∫ g, Real.exp (-(r g * t)) * c g ∂μ

theorem cbCurve_laplace_fubini {r c : Ω → ℝ} (hr : Measurable r) (hc : AEMeasurable c μ)
    (hp : ∀ᵐ g ∂μ, 0 < r g) (n : ℕ) (hi : Integrable (fun g ↦ c g / r g ^ (n + 1)) μ) :
    IntegrableOn (cbCurveLaplace μ r c n) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, cbCurveLaplace μ r c n t) =
      n.factorial * ∫ g, c g / r g ^ (n + 1) ∂μ := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let f (q : Ω × ℝ) := q.2 ^ n * Real.exp (-(r q.1 * q.2)) * c q.1
  have hm' : Measurable (fun q : Ω × ℝ ↦ q.2 ^ n * Real.exp (-(r q.1 * q.2))) := by fun_prop
  have hm : AEMeasurable f (μ.prod ν) :=
    hm'.aemeasurable.mul (hc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hf : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact hp.mono fun g hg ↦ (cbCurve_laplace_power n hg).1.mul_const (c g)
    refine (hi.norm.const_mul (n.factorial : ℝ)).congr ?_
    filter_upwards [hp] with g hg
    have he : (fun t ↦ ‖f (g,t)‖) =ᵐ[ν]
        fun t ↦ t ^ n * Real.exp (-(r g * t)) * ‖c g‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' := Set.mem_Ioi.mp ht
      dsimp only [f]
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    unfold ν at he ⊢
    rw [integral_congr_ae he, integral_mul_const, (cbCurve_laplace_power n hg).2,
      norm_div, Real.norm_of_nonneg (pow_nonneg hg.le _)]
    ring
  have he : cbCurveLaplace μ r c n = fun t ↦ ∫ g, f (g,t) ∂μ := by
    funext t
    simp only [f, cbCurveLaplace, mul_assoc, integral_const_mul]
  rw [he]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hf, integral_prod f hf, ← integral_const_mul]
  refine integral_congr_ae (hp.mono fun g hg ↦ ?_)
  simp only [f, ν, integral_mul_const, (cbCurve_laplace_power n hg).2]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {S : Matrix I I ℂ}

def cbCurveRead (S : Matrix I I ℂ) (g : Sample (Fin k × I)) :=
  (deletionRowOutput S g).trace.re

theorem cbCurve_read_pos (hk : 4 < k) (hS : S.PosSemidef) (hs : S.trace = 1) :
    ∀ᵐ g ∂law (Fin k × I), 0 < cbCurveRead S g := by
  simp only [cbCurveRead, cbCurve_probe]
  exact gaussianProbeTrace_ae_pos (by omega : 1 < k) _ hS.transpose
    ((Matrix.trace_transpose _).trans hs)

theorem cbCurve_ratio_lower (hk : 4 < k) (hS : S.PosSemidef) (hs : S.trace = 1)
    {c : Sample (Fin k × I) → ℝ} (hc : AllMoments (law (Fin k × I)) c)
    {n : ℕ} (hn : n ≤ 3) :
    Integrable (fun g ↦ c g / cbCurveRead S g ^ n) (law (Fin k × I)) := by
  have hi := memLp_one_iff_integrable.mp (hc 1 (by simp))
  have h₃ := cbCurve_ratio_integrable hk hS hs (u := fun g ↦ ‖c g‖)
    (fun p hp ↦ (hc p hp).norm) (fun g ↦ norm_nonneg _)
  have hr : Measurable (cbCurveRead (k := k) S) :=
    Complex.continuous_re.measurable.comp (measurable_cbTrace (measurable_cbCurveOutput S))
  refine (hi.norm.add h₃).mono' ((hi.aestronglyMeasurable.aemeasurable.div
    (hr.pow_const n).aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [cbCurve_read_pos hk hS hs] with g hg
  change ‖c g / cbCurveRead S g ^ n‖ ≤ ‖c g‖ + ‖c g‖ / cbCurveRead S g ^ 3
  rw [norm_div, Real.norm_of_nonneg (pow_nonneg hg.le _)]
  rcases le_total 1 (cbCurveRead S g) with h | h
  · exact (div_le_self (norm_nonneg _) (one_le_pow₀ h)).trans (le_add_of_nonneg_right (by positivity))
  · exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_of_le_one hg.le h hn)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem cbCurve_laplace_term (hk : 4 < k) (hS : S.PosSemidef) (hs : S.trace = 1)
    {c : Sample (Fin k × I) → ℝ} (hc : AllMoments (law (Fin k × I)) c)
    {n : ℕ} (hn : n ≤ 2) :
    let μ := law (Fin k × I)
    IntegrableOn (cbCurveLaplace μ (cbCurveRead S) c n) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, cbCurveLaplace μ (cbCurveRead S) c n t) =
      n.factorial * ∫ g, c g / cbCurveRead S g ^ (n + 1) ∂μ := by
  intro μ
  have hr : Measurable (cbCurveRead (k := k) S) :=
    Complex.continuous_re.measurable.comp (measurable_cbTrace (measurable_cbCurveOutput S))
  exact cbCurve_laplace_fubini hr (hc 1 (by simp)).aestronglyMeasurable.aemeasurable
    (cbCurve_read_pos hk hS hs) n (cbCurve_ratio_lower hk hS hs hc (by omega))

end PEPSProofs.ReadoutBorn

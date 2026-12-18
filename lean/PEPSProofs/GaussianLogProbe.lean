import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEPSProofs.GaussianSite
import PEPSProofs.LogProbeTrace
import QICLean.Probability.ComplexGaussian.Covariance
import QICLean.Probability.ComplexGaussian.RatioTail
import QICLean.Probability.HaarProjection

/-! Analytic estimates for `lem:probe`, the Gaussian log-probe. -/

namespace PEPSProofs

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Kronecker Matrix MatrixOrder

private theorem log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  let f (y : ℝ) := (y - y⁻¹) / 2 - Real.log y
  have h_deriv (y : ℝ) (hy : y ∈ Set.Ici 1) :
      HasDerivAt f ((1 - y⁻¹) ^ 2 / 2) y := by
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    convert (((hasDerivAt_id y).sub (hasDerivAt_inv hy_pos.ne')).div_const 2).sub
      (Real.hasDerivAt_log hy_pos.ne') using 1
    · rfl
    · rw [← inv_pow]
      ring
  have h_mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun y hy => (h_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (h_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(h_deriv y (interior_subset hy)).deriv]
      positivity
  have hb := h_mono (show (1 : ℝ) ∈ Set.Ici 1 from by simp) (Set.mem_Ici.mpr hx) hx
  simpa only [f, inv_one, sub_self, zero_div, Real.log_one, sub_zero, sub_nonneg] using hb

/-- Endpoint form of the logarithmic difference bound in `lem:probe`. It follows from
the trapezoid bound for the integral of the reciprocal on the interval between the probes. -/
theorem abs_log_sub_le_mean_inv_mul_abs_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log b - Real.log a| ≤ |b - a| * (a⁻¹ + b⁻¹) / 2 := by
  have h_of_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ≤ v) :
      |Real.log v - Real.log u| ≤ |v - u| * (u⁻¹ + v⁻¹) / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu h)), abs_of_nonneg (sub_nonneg.mpr h)]
    have h_ratio : 1 ≤ v / u := (le_div_iff₀ hu).mpr (by simpa using h)
    have h_log := log_le_half_sub_inv h_ratio
    rw [Real.log_div hv.ne' hu.ne', inv_div] at h_log
    convert h_log using 1
    field_simp
    ring
  by_cases h : a ≤ b
  · exact h_of_le ha hb h
  · rw [abs_sub_comm (Real.log b), abs_sub_comm b, add_comm a⁻¹]
    exact h_of_le hb ha (le_of_not_ge h)

/-- The squared Euclidean norm of an unnormalized Gaussian column of length `p`. -/
noncomputable def gaussianColumnEnergy {p : ℕ} (x : Sample (Fin p)) : ℝ :=
  ∑ i, ‖coordinate i x‖ ^ 2

private theorem measurable_gaussianColumnEnergy (p : ℕ) :
    Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  unfold gaussianColumnEnergy
  simp_rw [norm_coordinate_sq]
  fun_prop

private theorem gaussianColumnEnergy_eq_norm_sq {p : ℕ} (x : Sample (Fin p)) :
    gaussianColumnEnergy x = ‖x‖ ^ 2 / 2 := by
  simp only [gaussianColumnEnergy, norm_coordinate_sq, ← Finset.sum_div,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- A Gaussian column has positive energy almost surely as soon as it has one row. -/
theorem gaussianColumnEnergy_ae_pos {p : ℕ} (hp : 0 < p) :
    ∀ᵐ x ∂law (Fin p), 0 < gaussianColumnEnergy x := by
  let i : Fin p × Fin 2 := (⟨0, hp⟩, 0)
  have h_v : (EuclideanSpace.single i (1 : ℝ) : Sample (Fin p)) ≠ 0 := by simp
  have h0 := QICLean.HaarProjection.stdGaussian_singleton_zero h_v
  have h_ne : ∀ᵐ x : Sample (Fin p) ∂law (Fin p), x ≠ 0 := by
    rw [ae_iff, law]
    convert h0 using 2
    ext x
    simp
  filter_upwards [h_ne] with x hx
  rw [gaussianColumnEnergy_eq_norm_sq]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)

private theorem lintegral_exp_neg_mul_of_pos {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t))) = ENNReal.ofReal a⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le)),
    integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  simp [one_div]

private theorem lintegral_halfline_shifted_neg_power {p : ℕ} (hp : 1 < p) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ (-(p : ℝ)))) =
      ENNReal.ofReal ((p : ℝ) - 1)⁻¹ := by
  have hp_real : (1 : ℝ) < p := by exact_mod_cast hp
  have hp' : -(p : ℝ) < -1 := neg_lt_neg hp_real
  have h_int : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(p : ℝ))) (Set.Ioi 0) := by
    simpa only [add_comm (1 : ℝ)] using
      integrableOn_add_rpow_Ioi_of_lt hp' (show -(1 : ℝ) < 0 by norm_num)
  have h_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      (fun t : ℝ => (1 + t) ^ (-(p : ℝ))) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  congr 1
  let e := MeasurableEquiv.addLeft (1 : ℝ)
  have h_map : Measure.map e volume = volume := map_add_left_eq_self _ _
  have h_pre : e ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi 0 := by
    ext t
    change (1 < 1 + t) ↔ 0 < t
    constructor <;> intro h <;> linarith
  have h_shift := setIntegral_map_equiv (μ := volume) e (fun t : ℝ => t ^ (-(p : ℝ)))
    (Set.Ioi 1)
  rw [h_map, h_pre] at h_shift
  calc
    (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(p : ℝ))) =
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-(p : ℝ)) := h_shift.symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hp' zero_lt_one, Real.one_rpow]
      rw [show -(p : ℝ) + 1 = -((p : ℝ) - 1) by ring]
      rw [neg_div_neg_eq, one_div]

private theorem lintegral_gaussianColumnEnergy_inv {p : ℕ} (hp : 1 < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnEnergy x)⁻¹ ∂law (Fin p)) =
      ENNReal.ofReal ((p : ℝ) - 1)⁻¹ := by
  have h_meas := measurable_gaussianColumnEnergy p
  calc
    _ = ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t))) ∂law (Fin p) := by
      apply lintegral_congr_ae
      filter_upwards [gaussianColumnEnergy_ae_pos (zero_lt_one.trans hp)] with x hx
      exact (lintegral_exp_neg_mul_of_pos hx).symm
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x,
        ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t)) ∂law (Fin p) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact ((h_meas.comp measurable_fst).neg.mul measurable_snd).exp.ennreal_ofReal
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ (-(p : ℝ))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht' : -t < 1 := by linarith [Set.mem_Ioi.mp ht]
      have h_exponent (x : Sample (Fin p)) :
          -gaussianColumnEnergy x * t = ∑ i : Fin p, -t * ‖coordinate i x‖ ^ 2 := by
        rw [gaussianColumnEnergy, ← Finset.mul_sum]
        ring
      simp_rw [h_exponent]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_sum_mul_norm_coordinate_sq (fun _ => -t) (fun _ => ht'))
        (ae_of_all _ (fun _ => (Real.exp_pos _).le)),
        integral_exp_sum_mul_norm_coordinate_sq (fun _ => -t) (fun _ => ht')]
      congr 1
      rw [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
        Real.rpow_neg (by linarith [Set.mem_Ioi.mp ht]), Real.rpow_natCast]
    _ = _ := lintegral_halfline_shifted_neg_power hp

/-- Inverse first moment of the normalized squared norm of `p` standard complex Gaussians.
This gives the constant `p / (p - 1)` in the Gaussian log-probe. -/
theorem gaussianColumn_inverse_mean {p : ℕ} (hp : 1 < p) :
    Integrable (fun x : Sample (Fin p) => (gaussianColumnEnergy x / p)⁻¹) (law (Fin p)) ∧
      (∫ x, (gaussianColumnEnergy x / p)⁻¹ ∂law (Fin p)) = (p : ℝ) / (p - 1) := by
  have h_meas : AEStronglyMeasurable (fun x => (gaussianColumnEnergy x)⁻¹) (law (Fin p)) :=
    (measurable_gaussianColumnEnergy p).inv.aestronglyMeasurable
  have h_nn : 0 ≤ᵐ[law (Fin p)] (fun x => (gaussianColumnEnergy x)⁻¹) :=
    (gaussianColumnEnergy_ae_pos (zero_lt_one.trans hp)).mono fun _ hx => inv_nonneg.mpr hx.le
  have h_integrable : Integrable (fun x => (gaussianColumnEnergy x)⁻¹) (law (Fin p)) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable h_meas h_nn, lintegral_gaussianColumnEnergy_inv hp]
    exact ENNReal.ofReal_ne_top
  have h_mean : (∫ x, (gaussianColumnEnergy x)⁻¹ ∂law (Fin p)) = ((p : ℝ) - 1)⁻¹ := by
    have h := lintegral_gaussianColumnEnergy_inv hp
    rw [← ofReal_integral_eq_lintegral_ofReal h_integrable h_nn] at h
    have hp_real : (1 : ℝ) < p := by exact_mod_cast hp
    have h_real := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hp_real.le))] at h_real
  simp_rw [inv_div, div_eq_mul_inv (p : ℝ)]
  exact ⟨h_integrable.const_mul _, by rw [integral_const_mul, h_mean]⟩

/-- The diagonal entry of the Gaussian sample covariance coming from one column. -/
noncomputable def gaussianColumnMean {p : ℕ} (x : Sample (Fin p)) : ℝ :=
  gaussianColumnEnergy x / p

@[fun_prop] private theorem measurable_gaussianColumnMean (p : ℕ) :
    Measurable (gaussianColumnMean : Sample (Fin p) → ℝ) :=
  (measurable_gaussianColumnEnergy p).div_const _

theorem gaussianColumn_mean_eq_one {p : ℕ} (hp : 0 < p) :
    Integrable (gaussianColumnMean : Sample (Fin p) → ℝ) (law (Fin p)) ∧
      (∫ x, gaussianColumnMean x ∂law (Fin p)) = 1 := by
  have h_int (i : Fin p) : Integrable (fun x => ‖coordinate i x‖ ^ 2) (law (Fin p)) := by
    convert (memLp_coordinate_mul_conj i i).re.integrable one_le_two using 1
    ext x
    change _ = (coordinate i x * conj (coordinate i x)).re
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold gaussianColumnMean gaussianColumnEnergy
  refine ⟨(integrable_finsetSum _ (fun i _ => h_int i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => h_int i)]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [integral_coordinate_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self hp_ne]

/-- Law of independent columns of a standard complex Gaussian array. -/
noncomputable def gaussianColumnsLaw (ι : Type*) [Fintype ι] (p : ℕ) :
    Measure (ι → Sample (Fin p)) :=
  Measure.pi fun _ : ι => law (Fin p)

instance {ι : Type*} [Fintype ι] {p : ℕ} : IsProbabilityMeasure (gaussianColumnsLaw ι p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => law (Fin p)))

private theorem gaussianColumn_eval_measurePreserving {ι : Type*} [Fintype ι] (p : ℕ) (i : ι) :
    MeasurePreserving (fun ω => ω i) (gaussianColumnsLaw ι p) (law (Fin p)) :=
  measurePreserving_eval _ i

private theorem integral_gaussianColumn_eval {ι : Type*} [Fintype ι] {p : ℕ} (i : ι)
    {f : Sample (Fin p) → ℝ} (hf : Measurable f) :
    (∫ ω, f (ω i) ∂gaussianColumnsLaw ι p) = ∫ x, f x ∂law (Fin p) := by
  have h_eval := gaussianColumn_eval_measurePreserving p i
  conv_rhs => rw [← h_eval.map_eq]
  exact (integral_map h_eval.aemeasurable hf.aestronglyMeasurable).symm

private theorem gaussianColumnMean_eval_ae_pos {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 0 < p) (i : ι) :
    ∀ᵐ ω ∂gaussianColumnsLaw ι p, 0 < gaussianColumnMean (ω i) := by
  apply (gaussianColumn_eval_measurePreserving p i).quasiMeasurePreserving.ae
    (p := fun x => 0 < gaussianColumnMean x)
  filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
  exact div_pos hx (Nat.cast_pos.mpr hp)

private theorem gaussianColumnMean_ratio_moment {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 1 < p) (i j : ι) :
    Integrable (fun ω => gaussianColumnMean (ω i) / gaussianColumnMean (ω j))
      (gaussianColumnsLaw ι p) ∧
    (∫ ω, gaussianColumnMean (ω i) / gaussianColumnMean (ω j) ∂gaussianColumnsLaw ι p) ≤
      (p : ℝ) / (p - 1) := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans hp
  by_cases hij : i = j
  · subst j
    have h_eq : (fun ω => gaussianColumnMean (ω i) / gaussianColumnMean (ω i)) =ᵐ[
        gaussianColumnsLaw ι p] (fun _ => (1 : ℝ)) := by
      filter_upwards [gaussianColumnMean_eval_ae_pos hp₀ i] with ω hω
      exact div_self hω.ne'
    refine ⟨(integrable_const 1).congr h_eq.symm, ?_⟩
    rw [integral_congr_ae h_eq]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hp_real : (1 : ℝ) < p := by exact_mod_cast hp
    apply (le_div_iff₀ (sub_pos.mpr hp_real)).mpr
    linarith
  · let f : Sample (Fin p) → ℝ := gaussianColumnMean
    let g : Sample (Fin p) → ℝ := fun x => (gaussianColumnMean x)⁻¹
    have hmf : Measurable f := measurable_gaussianColumnMean p
    have hmg : Measurable g := hmf.inv
    have h_eval_indep : iIndepFun (fun (k : ι) (ω : ι → Sample (Fin p)) => ω k)
        (gaussianColumnsLaw ι p) := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have h_indep := (h_eval_indep.indepFun hij).comp hmf hmg
    have h_f := gaussianColumn_mean_eq_one hp₀
    have h_g := gaussianColumn_inverse_mean hp
    have h_eq (ω : ι → Sample (Fin p)) : gaussianColumnMean (ω i) / gaussianColumnMean (ω j) =
        f (ω i) * g (ω j) := div_eq_mul_inv _ _
    simp_rw [h_eq]
    have h_i := gaussianColumn_eval_measurePreserving p i
    have h_j := gaussianColumn_eval_measurePreserving p j
    have h_f_eval : Integrable (fun ω => f (ω i)) (gaussianColumnsLaw ι p) :=
      (integrable_map_measure hmf.aestronglyMeasurable h_i.aemeasurable).mp (by
        rw [h_i.map_eq]
        exact h_f.1)
    have h_g_eval : Integrable (fun ω => g (ω j)) (gaussianColumnsLaw ι p) :=
      (integrable_map_measure hmg.aestronglyMeasurable h_j.aemeasurable).mp (by
        rw [h_j.map_eq]
        exact h_g.1)
    refine ⟨h_indep.integrable_mul h_f_eval h_g_eval, ?_⟩
    rw [(h_eval_indep.indepFun hij).integral_fun_comp_mul_comp h_i.aemeasurable h_j.aemeasurable
      hmf.aestronglyMeasurable hmg.aestronglyMeasurable,
      integral_gaussianColumn_eval i hmf, integral_gaussianColumn_eval j hmg]
    change (∫ x, gaussianColumnMean x ∂law (Fin p)) *
      (∫ x, (gaussianColumnEnergy x / p)⁻¹ ∂law (Fin p)) ≤ _
    rw [h_f.2, h_g.2, one_mul]

/-- For a diagonal matrix of weights, its trace against the Gaussian covariance matrix. -/
noncomputable def gaussianDiagonalProbe {ι : Type*} [Fintype ι] {p : ℕ}
    (w : ι → ℝ) (x : ι → Sample (Fin p)) : ℝ :=
  ∑ i, w i * gaussianColumnMean (x i)

@[fun_prop] private theorem measurable_gaussianDiagonalProbe {ι : Type*} [Fintype ι] {p : ℕ}
    (w : ι → ℝ) : Measurable (gaussianDiagonalProbe (p := p) w) := by
  unfold gaussianDiagonalProbe
  fun_prop

private theorem gaussianColumnMean_nonneg {p : ℕ} (x : Sample (Fin p)) :
    0 ≤ gaussianColumnMean x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg p)

private theorem gaussianDiagonalProbe_nonneg {ι : Type*} [Fintype ι] {p : ℕ}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → Sample (Fin p)) :
    0 ≤ gaussianDiagonalProbe w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (gaussianColumnMean_nonneg (x i))

private theorem gaussianDiagonalProbe_ae_pos {ι : Type*} [Fintype ι] {p : ℕ} (hp : 0 < p)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h_mass : ∑ i, w i = 1) :
    ∀ᵐ x ∂gaussianColumnsLaw ι p, 0 < gaussianDiagonalProbe w x := by
  have h_exists : ∃ i ∈ Finset.univ, 0 < w i :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp (h_mass ▸ zero_lt_one)
  obtain ⟨i, hi, hwi⟩ := h_exists
  filter_upwards [gaussianColumnMean_eval_ae_pos hp i] with x hx
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (gaussianColumnMean_nonneg (x j)))
    ⟨i, hi, mul_pos hwi hx⟩

/-- The ratio bound for nonnegative diagonal weights against trace-one diagonal weights.
Jensen's inequality reduces the ratio to pairwise column moments. -/
theorem gaussianDiagonal_ratio_mean {ι : Type*} [Fintype ι] {p : ℕ} (hp : 1 < p)
    (u w : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (h_mass : ∑ i, w i = 1) :
    Integrable (fun x => gaussianDiagonalProbe u x / gaussianDiagonalProbe w x)
        (gaussianColumnsLaw ι p) ∧
      (∫ x, gaussianDiagonalProbe u x / gaussianDiagonalProbe w x ∂gaussianColumnsLaw ι p) ≤
        ((p : ℝ) / (p - 1)) * ∑ i, u i := by
  let μ := gaussianColumnsLaw ι p
  let ratio (x : ι → Sample (Fin p)) := gaussianDiagonalProbe u x / gaussianDiagonalProbe w x
  let pair (i j : ι) (x : ι → Sample (Fin p)) :=
    (u i * w j) * (gaussianColumnMean (x i) / gaussianColumnMean (x j))
  let majorant (x : ι → Sample (Fin p)) := ∑ i, ∑ j, pair i j x
  have h_pos : ∀ᵐ x ∂μ, ∀ i, 0 < gaussianColumnMean (x i) :=
    ae_all_iff.2 (fun i => gaussianColumnMean_eval_ae_pos (zero_lt_one.trans hp) i)
  have h_nonneg : 0 ≤ᵐ[μ] ratio := ae_of_all _ fun x =>
    div_nonneg (gaussianDiagonalProbe_nonneg u hu x) (gaussianDiagonalProbe_nonneg w hw x)
  have h_dom : ratio ≤ᵐ[μ] majorant := by
    filter_upwards [h_pos] with x hx
    have h_J : (gaussianDiagonalProbe w x)⁻¹ ≤ ∑ j, w j * (gaussianColumnMean (x j))⁻¹ := by
      simpa only [gaussianDiagonalProbe, smul_eq_mul, zpow_neg_one] using
        (convexOn_zpow (-1 : ℤ) : ConvexOn ℝ (Set.Ioi 0) fun t : ℝ => t ^ (-1 : ℤ)).map_sum_le
          (fun i _ => hw i) h_mass (fun i _ => hx i)
    calc
      ratio x = gaussianDiagonalProbe u x * (gaussianDiagonalProbe w x)⁻¹ := div_eq_mul_inv _ _
      _ ≤ gaussianDiagonalProbe u x * (∑ j, w j * (gaussianColumnMean (x j))⁻¹) :=
        mul_le_mul_of_nonneg_left h_J (gaussianDiagonalProbe_nonneg u hu x)
      _ = majorant x := by
        simp only [gaussianDiagonalProbe, majorant, pair, div_eq_mul_inv]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h_pair_int (i j : ι) : Integrable (pair i j) μ :=
    (gaussianColumnMean_ratio_moment hp i j).1.const_mul _
  have h_maj_int : Integrable majorant μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h_pair_int i j))
  have h_ratio_meas : Measurable ratio :=
    (measurable_gaussianDiagonalProbe u).div (measurable_gaussianDiagonalProbe w)
  have h_ratio_int : Integrable ratio μ := h_maj_int.mono_nonneg h_ratio_meas.aestronglyMeasurable
    h_nonneg h_dom
  refine ⟨h_ratio_int, ?_⟩
  calc
    (∫ x, ratio x ∂μ) ≤ ∫ x, majorant x ∂μ := integral_mono_ae h_ratio_int h_maj_int h_dom
    _ = ∑ i, ∑ j, ∫ x, pair i j x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h_pair_int i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => h_pair_int i j)
    _ ≤ ∑ i, ∑ j, (u i * w j) * ((p : ℝ) / (p - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      dsimp only [pair]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gaussianColumnMean_ratio_moment hp i j).2 (mul_nonneg (hu i) (hw j))
    _ = ∑ i, (u i * ((p : ℝ) / (p - 1))) * (∑ j, w j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ((p : ℝ) / (p - 1)) * ∑ i, u i := by
      simp_rw [h_mass, mul_one, ← Finset.sum_mul]
      exact mul_comm _ _

/-- Two inverse-moment bounds for an endpoint comparison suffice to control the mean
logarithmic difference. Here `y` is any pointwise upper bound on `|b - a|`. -/
theorem abs_log_sub_integrable_and_bounded_of_endpoint_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b y : Ω → ℝ) (bound : ℝ)
    (h_meas_a : AEMeasurable a μ) (h_meas_b : AEMeasurable b μ)
    (h_pos_a : ∀ᵐ x ∂μ, 0 < a x) (h_pos_b : ∀ᵐ x ∂μ, 0 < b x)
    (h_majorant : ∀ᵐ x ∂μ, |b x - a x| ≤ y x)
    (h_int_a : Integrable (fun x => y x / a x) μ) (h_int_b : Integrable (fun x => y x / b x) μ)
    (h_a : (∫ x, y x / a x ∂μ) ≤ bound) (h_b : (∫ x, y x / b x ∂μ) ≤ bound) :
    Integrable (fun x => |Real.log (b x) - Real.log (a x)|) μ ∧
      (∫ x, |Real.log (b x) - Real.log (a x)| ∂μ) ≤ bound := by
  let envelope (x : Ω) := (y x / a x + y x / b x) / 2
  have h_compare : ∀ᵐ x ∂μ, |Real.log (b x) - Real.log (a x)| ≤ envelope x := by
    filter_upwards [h_pos_a, h_pos_b, h_majorant] with x ha hb hy
    calc
      _ ≤ |b x - a x| * ((a x)⁻¹ + (b x)⁻¹) / 2 := abs_log_sub_le_mean_inv_mul_abs_sub ha hb
      _ ≤ y x * ((a x)⁻¹ + (b x)⁻¹) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy
          (add_nonneg (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le))) (by norm_num)
      _ = envelope x := by simp only [envelope, div_eq_mul_inv]; ring
  have h_envelope : Integrable envelope μ := (h_int_a.add h_int_b).div_const 2
  have h_meas : AEStronglyMeasurable (fun x => |Real.log (b x) - Real.log (a x)|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (h_meas_b.log.sub h_meas_a.log).norm.aestronglyMeasurable
  have h_int : Integrable (fun x => |Real.log (b x) - Real.log (a x)|) μ :=
    h_envelope.mono_nonneg h_meas (ae_of_all _ fun _ => abs_nonneg _) h_compare
  refine ⟨h_int, (integral_mono_ae h_int h_envelope h_compare).trans ?_⟩
  dsimp only [envelope]
  rw [integral_div, integral_add h_int_a h_int_b]
  linarith only [h_a, h_b]

/-- The Gaussian log-probe for diagonal density matrices. Zero eigenvalues are permitted.
The trace norm of the difference is the sum of the absolute diagonal differences. -/
theorem gaussian_diagonal_log_probe {ι : Type*} [Fintype ι] {p : ℕ} (hp : 1 < p)
    (ρ σ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ i, 0 ≤ σ i)
    (h_trace_ρ : ∑ i, ρ i = 1) (h_trace_σ : ∑ i, σ i = 1) :
    (∫ x, |Real.log (gaussianDiagonalProbe σ x) - Real.log (gaussianDiagonalProbe ρ x)|
      ∂gaussianColumnsLaw ι p) ≤ ((p : ℝ) / (p - 1)) * ∑ i, |σ i - ρ i| := by
  let d (i : ι) := |σ i - ρ i|
  have h_d : ∀ i, 0 ≤ d i := fun i => abs_nonneg (σ i - ρ i)
  have h_dom (x : ι → Sample (Fin p)) :
      |gaussianDiagonalProbe σ x - gaussianDiagonalProbe ρ x| ≤ gaussianDiagonalProbe d x := by
    have h_sub : gaussianDiagonalProbe σ x - gaussianDiagonalProbe ρ x =
        ∑ i, (σ i - ρ i) * gaussianColumnMean (x i) := by
      simp only [gaussianDiagonalProbe, sub_mul, Finset.sum_sub_distrib]
    rw [h_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_of_nonneg (gaussianColumnMean_nonneg (x i))]
  have h_pair_ρ := gaussianDiagonal_ratio_mean hp d ρ h_d hρ h_trace_ρ
  have h_pair_σ := gaussianDiagonal_ratio_mean hp d σ h_d hσ h_trace_σ
  exact (abs_log_sub_integrable_and_bounded_of_endpoint_bounds (gaussianColumnsLaw ι p)
    (gaussianDiagonalProbe ρ) (gaussianDiagonalProbe σ) (gaussianDiagonalProbe d) _
    (measurable_gaussianDiagonalProbe ρ).aemeasurable (measurable_gaussianDiagonalProbe σ).aemeasurable
    (gaussianDiagonalProbe_ae_pos (zero_lt_one.trans hp) ρ hρ h_trace_ρ)
    (gaussianDiagonalProbe_ae_pos (zero_lt_one.trans hp) σ hσ h_trace_σ)
    (ae_of_all _ h_dom) h_pair_ρ.1 h_pair_σ.1 h_pair_ρ.2 h_pair_σ.2).2

/-- Reassemble Gaussian columns into the single array representation used by QICLean. -/
def gaussianArrayOfColumns {ι : Type*} [Fintype ι] {p : ℕ} (cols : ι → Sample (Fin p)) :
    Sample (Fin p × ι) :=
  WithLp.toLp 2 fun j => cols j.1.2 (j.1.1, j.2)

/-- Read the columns of a standard circular complex Gaussian array. -/
def gaussianArrayColumns {ι : Type*} [Fintype ι] {p : ℕ} (x : Sample (Fin p × ι)) (i : ι) :
    Sample (Fin p) :=
  WithLp.toLp 2 fun j => x ((j.1, i), j.2)

@[fun_prop] private theorem measurable_gaussianArrayOfColumns {ι : Type*} [Fintype ι] {p : ℕ} :
    Measurable (gaussianArrayOfColumns : (ι → Sample (Fin p)) → Sample (Fin p × ι)) := by
  unfold gaussianArrayOfColumns
  fun_prop

@[fun_prop] private theorem measurable_gaussianArrayColumns {ι : Type*} [Fintype ι] {p : ℕ} :
    Measurable (gaussianArrayColumns : Sample (Fin p × ι) → (ι → Sample (Fin p))) := by
  unfold gaussianArrayColumns
  fun_prop

/-- The product of Gaussian column laws is exactly the Gaussian array law under reassembly. -/
theorem gaussianArrayOfColumns_measurePreserving {ι : Type*} [Fintype ι] (p : ℕ) :
    MeasurePreserving gaussianArrayOfColumns (gaussianColumnsLaw ι p) (law (Fin p × ι)) := by
  classical
  let γ := gaussianReal 0 1
  let raw := Measure.pi (fun _ : ι => Measure.pi (fun _ : Fin p × Fin 2 => γ))
  let lift_cols (y : ι → (Fin p × Fin 2) → ℝ) (i : ι) : Sample (Fin p) := WithLp.toLp 2 (y i)
  let flatten (y : ι → (Fin p × Fin 2) → ℝ) (j : (Fin p × ι) × Fin 2) : ℝ :=
    y j.1.2 (j.1.1, j.2)
  have h_flat_meas : Measurable flatten := by unfold flatten; fun_prop
  have h_lift_meas : Measurable lift_cols := by unfold lift_cols; fun_prop
  have h_flat : raw.map flatten = Measure.pi (fun _ : (Fin p × ι) × Fin 2 => γ) := by
    symm
    apply Measure.pi_eq
    intro t ht
    rw [Measure.map_apply h_flat_meas (.univ_pi ht)]
    have h_pre : flatten ⁻¹' Set.univ.pi t = Set.univ.pi (fun i =>
        Set.univ.pi (fun j : Fin p × Fin 2 => t ((j.1, i), j.2))) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, flatten]
      exact ⟨fun h i j => h ((j.1, i), j.2), fun h k => h k.1.2 (k.1.1, k.2)⟩
    rw [h_pre]
    simp only [raw, Measure.pi_pi]
    let perm : (ι × (Fin p × Fin 2)) ≃ ((Fin p × ι) × Fin 2) :=
      { toFun := fun j => ((j.2.1, j.1), j.2.2)
        invFun := fun k => (k.1.2, (k.1.1, k.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      (∏ i : ι, ∏ j : Fin p × Fin 2, γ (t ((j.1, i), j.2))) =
          ∏ k : ι × (Fin p × Fin 2), γ (t (perm k)) := by rw [Fintype.prod_prod_type]; rfl
      _ = ∏ k : (Fin p × ι) × Fin 2, γ (t k) := Fintype.prod_equiv perm _ _ (fun _ => rfl)
  have h_lift : raw.map lift_cols = gaussianColumnsLaw ι p := by
    have h_column := map_pi_eq_stdGaussian (ι := Fin p × Fin 2)
    have h_prob (i : ι) : IsProbabilityMeasure ((Measure.pi fun _ : Fin p × Fin 2 => γ).map
        (WithLp.toLp 2 : ((Fin p × Fin 2) → ℝ) → Sample (Fin p))) := by
      rw [h_column]; infer_instance
    have h_sigma (i : ι) : SigmaFinite ((Measure.pi fun _ : Fin p × Fin 2 => γ).map
        (WithLp.toLp 2 : ((Fin p × Fin 2) → ℝ) → Sample (Fin p))) := by infer_instance
    change raw.map lift_cols = Measure.pi (fun _ : ι => stdGaussian (Sample (Fin p)))
    rw [← h_column]
    exact Measure.pi_map_pi (fun _ => by fun_prop)
  refine ⟨measurable_gaussianArrayOfColumns, ?_⟩
  have h_comp : gaussianArrayOfColumns ∘ lift_cols = WithLp.toLp 2 ∘ flatten := rfl
  rw [← h_lift, Measure.map_map measurable_gaussianArrayOfColumns h_lift_meas,
    h_comp, ← Measure.map_map (by fun_prop) h_flat_meas, h_flat]
  exact map_pi_eq_stdGaussian

/-- Reading the columns of the Gaussian array gives independent Gaussian columns. -/
theorem gaussianArrayColumns_measurePreserving {ι : Type*} [Fintype ι] (p : ℕ) :
    MeasurePreserving gaussianArrayColumns (law (Fin p × ι)) (gaussianColumnsLaw ι p) := by
  refine ⟨measurable_gaussianArrayColumns, ?_⟩
  have h := gaussianArrayOfColumns_measurePreserving (ι := ι) p
  have h_comp : gaussianArrayColumns ∘ gaussianArrayOfColumns =
      (id : (ι → Sample (Fin p)) → _) := rfl
  rw [← h.map_eq, Measure.map_map measurable_gaussianArrayColumns h.measurable, h_comp, Measure.map_id]

private def gaussianRowsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (Fin p × ι) ℂ :=
  ⟨(1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (U : Matrix ι ι ℂ),
    Matrix.kronecker_mem_unitary (one_mem _) U.property⟩

/-- Apply the same adjoint unitary to every physical row of the Gaussian array. -/
noncomputable def gaussianRotateRows {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) : Sample (Fin p × ι) ≃ₗᵢ[ℝ] Sample (Fin p × ι) :=
  (QICLean.HaarProjection.sampleEquiv.trans
    (QICLean.HaarProjection.starAction (gaussianRowsUnitary p U))).trans
      QICLean.HaarProjection.sampleEquiv.symm

/-- A unitary change of virtual basis preserves all physical rows' joint Gaussian law. -/
theorem gaussianRotateRows_measurePreserving {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) :
    MeasurePreserving (gaussianRotateRows p U) (law (Fin p × ι)) (law (Fin p × ι)) :=
  ⟨(gaussianRotateRows p U).continuous.measurable, stdGaussian_map (gaussianRotateRows p U)⟩

/-- Coordinate formula for the unitary change of basis in each physical row. -/
theorem coordinate_gaussianRotateRows {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (U : Matrix.unitaryGroup ι ℂ) (x : Sample (Fin p × ι)) (s : Fin p) (i : ι) :
    coordinate (s, i) (gaussianRotateRows p U x) =
      ∑ j, (U : Matrix ι ι ℂ)ᴴ i j * coordinate (s, j) x := by
  open QICLean.HaarProjection in
  have h_coordinate (v : Sample (Fin p × ι)) (k : Fin p × ι) :
      coordinate k v = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (sampleEquiv v) k := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (coordinate_eq v) k
  open QICLean.HaarProjection in
  have h_rot : sampleEquiv (gaussianRotateRows p U x) =
      starAction (gaussianRowsUnitary p U) (sampleEquiv x) := by
    simp [gaussianRotateRows]
  rw [h_coordinate, h_rot]
  change _ * (QICLean.HaarProjection.starAction (gaussianRowsUnitary p U)
    (QICLean.HaarProjection.sampleEquiv x)).ofLp (s, i) = _
  rw [QICLean.HaarProjection.ofLp_starAction]
  simp only [Matrix.star_eq_conjTranspose, gaussianRowsUnitary, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h_coordinate]
  ring

private noncomputable def gaussianArrayMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (x : Sample (Fin p × ι)) : Matrix ι (Fin p) ℂ :=
  fun i s => coordinate (s, i) x

/-- The sample covariance `p⁻¹ ∑_s a_s a_s†` in `lem:probe`. -/
noncomputable def gaussianProbeMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (x : Sample (Fin p × ι)) : Matrix ι ι ℂ :=
  (p : ℝ)⁻¹ • (gaussianArrayMatrix x * (gaussianArrayMatrix x)ᴴ)

theorem gaussianProbeMatrix_apply {ι : Type*} [Fintype ι] {p : ℕ} (x : Sample (Fin p × ι))
    (i j : ι) : gaussianProbeMatrix x i j = gaussianSiteEntry p i j x := by
  simp only [gaussianProbeMatrix, gaussianArrayMatrix, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, gaussianSiteEntry, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem gaussianProbeMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (x : Sample (Fin p × ι)) : (gaussianProbeMatrix x).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose _))

theorem gaussianProbeMatrix_rotate {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (U : Matrix.unitaryGroup ι ℂ) (x : Sample (Fin p × ι)) :
    gaussianProbeMatrix (gaussianRotateRows p U x) =
      (U : Matrix ι ι ℂ)ᴴ * gaussianProbeMatrix x * (U : Matrix ι ι ℂ) := by
  have h_rows : gaussianArrayMatrix (gaussianRotateRows p U x) =
      (U : Matrix ι ι ℂ)ᴴ * gaussianArrayMatrix x := by
    ext i s
    exact coordinate_gaussianRotateRows U x s i
  simp only [gaussianProbeMatrix, h_rows, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private theorem coordinate_gaussianArrayColumns {ι : Type*} [Fintype ι] {p : ℕ}
    (x : Sample (Fin p × ι)) (s : Fin p) (i : ι) :
    coordinate s (gaussianArrayColumns x i) = coordinate (s, i) x := by
  simp only [coordinate_apply, gaussianArrayColumns]

theorem gaussianProbeMatrix_re_diag {ι : Type*} [Fintype ι] {p : ℕ}
    (x : Sample (Fin p × ι)) (i : ι) :
    (gaussianProbeMatrix x i i).re = gaussianColumnMean (gaussianArrayColumns x i) := by
  simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_re, gaussianColumnMean, gaussianColumnEnergy,
    coordinate_gaussianArrayColumns, div_eq_inv_mul]

/-- Trace of a matrix against the sampled complex covariance. -/
noncomputable def gaussianProbeTrace {ι : Type*} [Fintype ι] {p : ℕ}
    (A : Matrix ι ι ℂ) (x : Sample (Fin p × ι)) : ℝ :=
  (A * gaussianProbeMatrix x).trace.re

theorem gaussianProbeTrace_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (w : ι → ℝ) (x : Sample (Fin p × ι)) :
    gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x =
      gaussianDiagonalProbe w (gaussianArrayColumns x) := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Complex.re_ofReal_mul, Complex.re_sum, gaussianProbeMatrix_re_diag, gaussianDiagonalProbe]

@[fun_prop] private theorem measurable_gaussianProbeMatrix_apply {ι : Type*} [Fintype ι]
    {p : ℕ} (i j : ι) : Measurable (fun x : Sample (Fin p × ι) => gaussianProbeMatrix x i j) := by
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
  fun_prop

@[fun_prop] theorem measurable_gaussianProbeTrace {ι : Type*} [Fintype ι]
    {p : ℕ} (A : Matrix ι ι ℂ) : Measurable (gaussianProbeTrace (p := p) A) := by
  change Measurable (fun x => (A * gaussianProbeMatrix x).trace.re)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ =>
    Complex.continuous_re.measurable.comp (measurable_const.mul (measurable_gaussianProbeMatrix_apply j i))))

private def gaussianColumnSign {ι : Type*} [DecidableEq ι] (i j : ι) : ℂ :=
  if j = i then -1 else 1

private def gaussianColumnSignUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal (gaussianColumnSign i), Matrix.diagonal_mem_unitary.mpr (by
    apply Unitary.mem_iff.mpr
    constructor <;> ext j <;> by_cases h : j = i <;> simp [gaussianColumnSign, h])⟩

private theorem gaussianProbeMatrix_rotate_sign {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (k i j : ι) (x : Sample (Fin p × ι)) :
    gaussianProbeMatrix (gaussianRotateRows p (gaussianColumnSignUnitary k) x) i j =
      gaussianColumnSign k i * gaussianProbeMatrix x i j * gaussianColumnSign k j := by
  rw [gaussianProbeMatrix_rotate]
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [gaussianColumnSignUnitary, gaussianColumnSign, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

private theorem gaussianProbeTrace_rotate_sign_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (k : ι) (w : ι → ℝ) (x : Sample (Fin p × ι)) :
    gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ))
      (gaussianRotateRows p (gaussianColumnSignUnitary k) x) =
    gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    gaussianProbeMatrix_rotate_sign]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = k <;> simp [gaussianColumnSign, hi]

private noncomputable def gaussianProbeTraceTerm {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : Matrix ι ι ℂ) (w : ι → ℝ) (i j : ι) (x : Sample (Fin p × ι)) : ℝ :=
  (A i j * gaussianProbeMatrix x j i).re /
    gaussianProbeTrace (Matrix.diagonal fun k => (w k : ℂ)) x

@[fun_prop] private theorem measurable_gaussianProbeTraceTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (A : Matrix ι ι ℂ) (w : ι → ℝ) (i j : ι) :
    Measurable (gaussianProbeTraceTerm (p := p) A w i j) := by
  exact (Complex.continuous_re.measurable.comp (measurable_const.mul
    (measurable_gaussianProbeMatrix_apply j i))).div (measurable_gaussianProbeTrace _)

private theorem integral_gaussianProbeTraceTerm_off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (A : Matrix ι ι ℂ) (w : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (∫ x, gaussianProbeTraceTerm A w i j x ∂law (Fin p × ι)) = 0 := by
  let R := gaussianRotateRows p (gaussianColumnSignUnitary j)
  let μ := law (Fin p × ι)
  let f := gaussianProbeTraceTerm (p := p) A w i j
  have hR := gaussianRotateRows_measurePreserving p (gaussianColumnSignUnitary j)
  have h_neg (x : Sample (Fin p × ι)) : f (R x) = -(f x) := by
    simp only [f, R, gaussianProbeTraceTerm, gaussianProbeTrace_rotate_sign_diagonal,
      gaussianProbeMatrix_rotate_sign, gaussianColumnSign, ite_true, hij, ite_false, neg_one_mul,
      mul_one, mul_neg, Complex.neg_re, neg_div]
  have h_integral := integral_map hR.aemeasurable (measurable_gaussianProbeTraceTerm A w i j).aestronglyMeasurable
  change (∫ x, f x ∂μ.map R) = (∫ x, f (R x) ∂μ) at h_integral
  rw [show μ.map R = μ from hR.map_eq] at h_integral
  simp_rw [h_neg, integral_neg] at h_integral
  linarith only [h_integral]

private theorem gaussianProbeMatrix_norm_le_diag_mean {ι : Type*} [Fintype ι] {p : ℕ}
    (x : Sample (Fin p × ι)) (i j : ι) :
    ‖gaussianProbeMatrix x i j‖ ≤ ((gaussianProbeMatrix x i i).re + (gaussianProbeMatrix x j j).re) / 2 := by
  have hp_inv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ = (p : ℝ)⁻¹ * ‖∑ s : Fin p, coordinate (s, i) x * conj (coordinate (s, j) x)‖ := by
      rw [gaussianProbeMatrix_apply, gaussianSiteEntry, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (p : ℝ)⁻¹ * ∑ s : Fin p, ‖coordinate (s, i) x * conj (coordinate (s, j) x)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp_inv
    _ ≤ (p : ℝ)⁻¹ * ∑ s : Fin p, (‖coordinate (s, i) x‖ ^ 2 + ‖coordinate (s, j) x‖ ^ 2) / 2 := by
      apply mul_le_mul_of_nonneg_left _ hp_inv
      apply Finset.sum_le_sum
      intro s _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖coordinate (s, i) x‖ - ‖coordinate (s, j) x‖)]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [gaussianProbeMatrix_re_diag, gaussianColumnMean, gaussianColumnEnergy,
        coordinate_gaussianArrayColumns, div_eq_mul_inv]
      ring

private theorem gaussianProbeTrace_diagonal_ae_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 0 < p) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h_mass : ∑ i, w i = 1) :
    ∀ᵐ x ∂law (Fin p × ι), 0 < gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x := by
  simp_rw [gaussianProbeTrace_diagonal]
  exact (gaussianArrayColumns_measurePreserving p).quasiMeasurePreserving.ae
    (p := fun cols => 0 < gaussianDiagonalProbe w cols) (gaussianDiagonalProbe_ae_pos hp w hw h_mass)

private theorem gaussianProbeTrace_ratio_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 1 < p) (u w : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (h_mass : ∑ i, w i = 1) :
    Integrable (fun x => gaussianProbeTrace (Matrix.diagonal fun i => (u i : ℂ)) x /
      gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x) (law (Fin p × ι)) ∧
    (∫ x, gaussianProbeTrace (Matrix.diagonal fun i => (u i : ℂ)) x /
      gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x ∂law (Fin p × ι)) ≤
      ((p : ℝ) / (p - 1)) * ∑ i, u i := by
  simp_rw [gaussianProbeTrace_diagonal]
  have h_mp := gaussianArrayColumns_measurePreserving (ι := ι) p
  have h_meas : Measurable (fun x : ι → Sample (Fin p) =>
      gaussianDiagonalProbe u x / gaussianDiagonalProbe w x) :=
    (measurable_gaussianDiagonalProbe u).div (measurable_gaussianDiagonalProbe w)
  have h_cols := gaussianDiagonal_ratio_mean hp u w hu hw h_mass
  refine ⟨(integrable_map_measure h_meas.aestronglyMeasurable h_mp.aemeasurable).mp ?_, ?_⟩
  · rw [h_mp.map_eq]
    exact h_cols.1
  · rw [← integral_map h_mp.aemeasurable h_meas.aestronglyMeasurable, h_mp.map_eq]
    exact h_cols.2

private theorem integrable_gaussianProbeMatrix_diag_over_probeTrace_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : 1 < p) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h_mass : ∑ i, w i = 1) (i : ι) :
    Integrable (fun x => (gaussianProbeMatrix x i i).re /
      gaussianProbeTrace (Matrix.diagonal fun j => (w j : ℂ)) x) (law (Fin p × ι)) := by
  let u (j : ι) : ℝ := if j = i then 1 else 0
  have hu (j : ι) : 0 ≤ u j := by by_cases h : j = i <;> simp [u, h]
  have h_eq (x : Sample (Fin p × ι)) :
      gaussianProbeTrace (Matrix.diagonal fun j => (u j : ℂ)) x = (gaussianProbeMatrix x i i).re := by
    rw [gaussianProbeTrace_diagonal, gaussianProbeMatrix_re_diag]
    simp [gaussianDiagonalProbe, u, ite_mul]
  have h_int := (gaussianProbeTrace_ratio_diagonal hp u w hu hw h_mass).1
  simpa only [h_eq] using h_int

private theorem integrable_gaussianProbeTraceTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 < p) (A : Matrix ι ι ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h_mass : ∑ i, w i = 1) (i j : ι) :
    Integrable (gaussianProbeTraceTerm (p := p) A w i j) (law (Fin p × ι)) := by
  let den := gaussianProbeTrace (p := p) (Matrix.diagonal fun k => (w k : ℂ))
  let majorant (x : Sample (Fin p × ι)) := ‖A i j‖ *
    (((gaussianProbeMatrix x j j).re / den x + (gaussianProbeMatrix x i i).re / den x) / 2)
  have h_i := integrable_gaussianProbeMatrix_diag_over_probeTrace_diagonal hp w hw h_mass i
  have h_j := integrable_gaussianProbeMatrix_diag_over_probeTrace_diagonal hp w hw h_mass j
  have h_majorant : Integrable majorant (law (Fin p × ι)) :=
    ((h_j.add h_i).div_const 2).const_mul _
  apply h_majorant.mono' (measurable_gaussianProbeTraceTerm A w i j).aestronglyMeasurable
  filter_upwards [gaussianProbeTrace_diagonal_ae_pos (zero_lt_one.trans hp) w hw h_mass] with x hx
  have h_pos : 0 < den x := hx
  have h_norm : |(A i j * gaussianProbeMatrix x j i).re| ≤
      ‖A i j‖ * (((gaussianProbeMatrix x j j).re + (gaussianProbeMatrix x i i).re) / 2) := calc
    _ ≤ ‖A i j * gaussianProbeMatrix x j i‖ := Complex.abs_re_le_norm _
    _ = ‖A i j‖ * ‖gaussianProbeMatrix x j i‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussianProbeMatrix_norm_le_diag_mean x j i) (norm_nonneg _)
  calc
    ‖gaussianProbeTraceTerm A w i j x‖ = |(A i j * gaussianProbeMatrix x j i).re| / den x := by
      simp only [gaussianProbeTraceTerm, den, Real.norm_eq_abs, abs_div, abs_of_pos h_pos]
    _ ≤ ‖A i j‖ * (((gaussianProbeMatrix x j j).re + (gaussianProbeMatrix x i i).re) / 2) / den x :=
      div_le_div_of_nonneg_right h_norm h_pos.le
    _ = majorant x := by simp only [majorant, div_eq_mul_inv]; ring

private theorem gaussianProbeTrace_ratio_diagonal_den {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 < p) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h_mass : ∑ i, w i = 1) :
    Integrable (fun x => gaussianProbeTrace A x /
      gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x) (law (Fin p × ι)) ∧
    (∫ x, gaussianProbeTrace A x /
      gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) x ∂law (Fin p × ι)) ≤
      ((p : ℝ) / (p - 1)) * A.trace.re := by
  let μ := law (Fin p × ι)
  let den := gaussianProbeTrace (p := p) (Matrix.diagonal fun i => (w i : ℂ))
  let entry := gaussianProbeTraceTerm (p := p) A w
  let u (i : ι) := (A i i).re
  have h_u (i : ι) : 0 ≤ u i := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
  have h_diag (i : ι) : (u i : ℂ) = A i i := Complex.ext rfl (by
    rw [Complex.ofReal_im, (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).2])
  have h_expanded (x : Sample (Fin p × ι)) : gaussianProbeTrace A x / den x =
      ∑ i, ∑ j, entry i j x := by
    simp only [gaussianProbeTraceTerm, gaussianProbeTrace, entry, den, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Complex.re_sum, Finset.sum_div]
  have h_entry_int (i j : ι) : Integrable (entry i j) μ :=
    integrable_gaussianProbeTraceTerm hp A w hw h_mass i j
  have h_diag_expanded (x : Sample (Fin p × ι)) : (∑ i, entry i i x) =
      gaussianProbeTrace (Matrix.diagonal fun i => (u i : ℂ)) x / den x := by
    simp only [entry, gaussianProbeTraceTerm, den, gaussianProbeTrace, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_mul, h_diag, Complex.re_sum, Finset.sum_div]
  have h_sum_int : Integrable (fun x => ∑ i, ∑ j, entry i j x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h_entry_int i j))
  refine ⟨h_sum_int.congr (ae_of_all μ fun x => (h_expanded x).symm), ?_⟩
  calc
    (∫ x, gaussianProbeTrace A x / den x ∂μ) = ∫ x, ∑ i, ∑ j, entry i j x ∂μ := by
      simp_rw [h_expanded]
    _ = ∑ i, ∑ j, ∫ x, entry i j x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h_entry_int i j))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => h_entry_int i j))
    _ = ∑ i, ∫ x, entry i i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j _ hji
      exact integral_gaussianProbeTraceTerm_off_diagonal A w hji.symm
    _ = ∫ x, gaussianProbeTrace (Matrix.diagonal fun i => (u i : ℂ)) x / den x ∂μ := by
      rw [← integral_finsetSum _ (fun i _ => h_entry_int i i)]
      simp_rw [h_diag_expanded]
    _ ≤ ((p : ℝ) / (p - 1)) * ∑ i, u i := (gaussianProbeTrace_ratio_diagonal hp u w h_u hw h_mass).2
    _ = ((p : ℝ) / (p - 1)) * A.trace.re := by simp only [u, Matrix.trace, Matrix.diag_apply, Complex.re_sum]

private theorem trace_unitaryConjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, show (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 from
    Unitary.coe_mul_star_self U, Matrix.one_mul]

theorem gaussianProbeTrace_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (x : Sample (Fin p × ι)) :
    gaussianProbeTrace ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) (gaussianRotateRows p U x) =
      gaussianProbeTrace A x := by
  let V := (U : Matrix ι ι ℂ)
  have h_cancel : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  have h_mul : (Vᴴ * A * V) * (Vᴴ * gaussianProbeMatrix x * V) =
      Vᴴ * (A * gaussianProbeMatrix x) * V := calc
    _ = (Vᴴ * A) * (V * Vᴴ) * (gaussianProbeMatrix x * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h_cancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [gaussianProbeTrace, gaussianProbeMatrix_rotate]
  change ((Vᴴ * A * V) * (Vᴴ * gaussianProbeMatrix x * V)).trace.re = _
  rw [h_mul, trace_unitaryConjugate U (A * gaussianProbeMatrix x)]
  rfl

/-- The Gaussian mean ratio bound for an arbitrary positive numerator and a density denominator.
The scalar readout of the denominator is positive almost surely, including for singular states. -/
theorem gaussianProbeTrace_ratio_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 1 < p) (A τ : Matrix ι ι ℂ) (hA : A.PosSemidef) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1) :
    (∀ᵐ x ∂law (Fin p × ι), 0 < gaussianProbeTrace τ x) ∧
    Integrable (fun x => gaussianProbeTrace A x / gaussianProbeTrace τ x) (law (Fin p × ι)) ∧
    (∫ x, gaussianProbeTrace A x / gaussianProbeTrace τ x ∂law (Fin p × ι)) ≤
      ((p : ℝ) / (p - 1)) * A.trace.re := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let V := (U : Matrix ι ι ℂ)
  let w := hτ.isHermitian.eigenvalues
  let A' := Vᴴ * A * V
  let D := Matrix.diagonal fun i => (w i : ℂ)
  let μ := law (Fin p × ι)
  let R := gaussianRotateRows p U
  have hD : Vᴴ * τ * V = D := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hw : ∀ i, 0 ≤ w i := hτ.eigenvalues_nonneg
  have h_mass : (∑ i, w i) = 1 := by
    have h : τ.trace.re = ∑ i, ((w i : ℂ)).re := by
      rw [← Complex.re_sum]
      exact congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    rw [h_trace, Complex.one_re] at h
    simpa only [Complex.ofReal_re] using h.symm
  have hA' : A'.PosSemidef := hA.conjTranspose_mul_mul_same V
  have h_ratio := gaussianProbeTrace_ratio_diagonal_den hp A' hA' w hw h_mass
  have h_mp := gaussianRotateRows_measurePreserving p U
  have h_τ (x : Sample (Fin p × ι)) : gaussianProbeTrace D (R x) = gaussianProbeTrace τ x := by
    rw [← hD]
    exact gaussianProbeTrace_conjugate U τ x
  have h_A (x : Sample (Fin p × ι)) : gaussianProbeTrace A' (R x) = gaussianProbeTrace A x :=
    gaussianProbeTrace_conjugate U A x
  have h_pos : ∀ᵐ x ∂μ, 0 < gaussianProbeTrace τ x := by
    have h := h_mp.quasiMeasurePreserving.ae (p := fun x => 0 < gaussianProbeTrace D x)
      (gaussianProbeTrace_diagonal_ae_pos (zero_lt_one.trans hp) w hw h_mass)
    filter_upwards [h] with x hx
    exact h_τ x ▸ hx
  have h_meas : Measurable (fun x => gaussianProbeTrace A' x / gaussianProbeTrace D x) :=
    (measurable_gaussianProbeTrace (p := p) A').div (measurable_gaussianProbeTrace D)
  have h_int : Integrable (fun x => gaussianProbeTrace A' (R x) / gaussianProbeTrace D (R x)) μ :=
    (integrable_map_measure h_meas.aestronglyMeasurable h_mp.aemeasurable).mp (by
      rw [h_mp.map_eq]
      exact h_ratio.1)
  refine ⟨h_pos, by simpa only [h_A, h_τ] using h_int, ?_⟩
  calc
    (∫ x, gaussianProbeTrace A x / gaussianProbeTrace τ x ∂μ) =
        ∫ x, gaussianProbeTrace A' (R x) / gaussianProbeTrace D (R x) ∂μ := by simp only [h_A, h_τ]
    _ = ∫ x, gaussianProbeTrace A' x / gaussianProbeTrace D x ∂μ := by
      have h := integral_map h_mp.aemeasurable h_meas.aestronglyMeasurable
      rw [h_mp.map_eq] at h
      exact h.symm
    _ ≤ ((p : ℝ) / (p - 1)) * A'.trace.re := h_ratio.2
    _ = _ := by rw [show A'.trace = A.trace from trace_unitaryConjugate U A]

/-- The Gaussian readout of any trace-one positive semidefinite matrix is almost surely positive. -/
theorem gaussianProbeTrace_ae_pos_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 0 < p) (τ : Matrix ι ι ℂ) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1) :
    ∀ᵐ x ∂law (Fin p × ι), 0 < gaussianProbeTrace τ x := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  have hD : (U : Matrix ι ι ℂ)ᴴ * τ * (U : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hsum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [h_trace, Complex.re_sum, w] using h.symm
  have ha := gaussianProbeTrace_diagonal_ae_pos hp w hτ.eigenvalues_nonneg hsum
  filter_upwards [(gaussianRotateRows_measurePreserving p U).quasiMeasurePreserving.ae ha] with x hx
  rw [← gaussianProbeTrace_conjugate U τ x, hD]
  exact hx

theorem gaussianProbeTrace_ae_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 1 < p) (τ : Matrix ι ι ℂ) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1) :
    ∀ᵐ x ∂law (Fin p × ι), 0 < gaussianProbeTrace τ x :=
  gaussianProbeTrace_ae_pos_of_pos (zero_lt_one.trans hp) τ hτ h_trace

private theorem gaussianProbeTrace_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (x : Sample (Fin p × ι)) :
    |gaussianProbeTrace σ x - gaussianProbeTrace ρ x| ≤ gaussianProbeTrace (CFC.abs (σ - ρ)) x := by
  rw [gaussianProbeTrace, gaussianProbeTrace, gaussianProbeTrace, ← Complex.sub_re, ← Matrix.trace_sub,
    ← Matrix.sub_mul]
  exact abs_re_trace_mul_le_trace_abs_mul (hσ.sub hρ) (gaussianProbeMatrix_posSemidef x)

/-- Mean absolute relative error between two readouts with a density matrix as the denominator. -/
theorem gaussian_relative_probe_integrable_and_bound {p n : ℕ} (hp : 1 < p)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian)
    (h_trace_ρ : ρ.trace = 1) :
    Integrable (fun x => |gaussianProbeTrace σ x / gaussianProbeTrace ρ x - 1|)
        (law (Fin p × Fin n)) ∧
      (∫ x, |gaussianProbeTrace σ x / gaussianProbeTrace ρ x - 1|
        ∂law (Fin p × Fin n)) ≤ ((p : ℝ) / (p - 1)) * Matrix.traceNorm (σ - ρ) := by
  let A := CFC.abs (σ - ρ)
  let μ := law (Fin p × Fin n)
  let err (x : Sample (Fin p × Fin n)) := |gaussianProbeTrace σ x / gaussianProbeTrace ρ x - 1|
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  have h_ratio := gaussianProbeTrace_ratio_bound hp A ρ hA hρ h_trace_ρ
  have h_meas : AEStronglyMeasurable err μ := by
    have h_div : Measurable (fun x : Sample (Fin p × Fin n) => gaussianProbeTrace σ x / gaussianProbeTrace ρ x) :=
      (measurable_gaussianProbeTrace σ).div (measurable_gaussianProbeTrace ρ)
    simpa only [err, Real.norm_eq_abs] using (h_div.sub_const 1).norm.aestronglyMeasurable
  have h_dom : ∀ᵐ x ∂μ, err x ≤ gaussianProbeTrace A x / gaussianProbeTrace ρ x := by
    filter_upwards [h_ratio.1] with x hx
    have h_eq : gaussianProbeTrace σ x / gaussianProbeTrace ρ x - 1 =
        (gaussianProbeTrace σ x - gaussianProbeTrace ρ x) / gaussianProbeTrace ρ x := by
      rw [sub_div, div_self hx.ne']
    dsimp only [err]
    rw [h_eq, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (gaussianProbeTrace_abs_sub_le hρ.isHermitian hσ x) hx.le
  have h_err := h_ratio.2.1.mono_nonneg h_meas (ae_of_all μ fun x => abs_nonneg _) h_dom
  refine ⟨h_err, (integral_mono_ae h_err h_ratio.2.1 h_dom).trans ?_⟩
  rw [Matrix.traceNorm_eq_re_trace_abs]
  exact h_ratio.2.2

/-- Gaussian log-probe (`lem:probe`). For every pair of density matrices, including singular
ones, the mean log-readout difference is at most `p / (p - 1)` times their trace distance
with the unhalved trace-norm convention of the paper. -/
theorem gaussian_log_probe_integrable_and_bound {p n : ℕ} (hp : 1 < p)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h_trace_ρ : ρ.trace = 1) (h_trace_σ : σ.trace = 1) :
    Integrable (fun x => |Real.log (gaussianProbeTrace σ x) - Real.log (gaussianProbeTrace ρ x)|)
        (law (Fin p × Fin n)) ∧
      (∫ x, |Real.log (gaussianProbeTrace σ x) - Real.log (gaussianProbeTrace ρ x)|
        ∂law (Fin p × Fin n)) ≤ ((p : ℝ) / (p - 1)) * Matrix.traceNorm (σ - ρ) := by
  let A := CFC.abs (σ - ρ)
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  have h_dom (x : Sample (Fin p × Fin n)) :
      |gaussianProbeTrace σ x - gaussianProbeTrace ρ x| ≤ gaussianProbeTrace A x :=
    gaussianProbeTrace_abs_sub_le hρ.isHermitian hσ.isHermitian x
  have h_ratio_ρ := gaussianProbeTrace_ratio_bound hp A ρ hA hρ h_trace_ρ
  have h_ratio_σ := gaussianProbeTrace_ratio_bound hp A σ hA hσ h_trace_σ
  rw [Matrix.traceNorm_eq_re_trace_abs]
  exact abs_log_sub_integrable_and_bounded_of_endpoint_bounds (law (Fin p × Fin n))
    (gaussianProbeTrace ρ) (gaussianProbeTrace σ) (gaussianProbeTrace A) _
    (measurable_gaussianProbeTrace ρ).aemeasurable (measurable_gaussianProbeTrace σ).aemeasurable
    h_ratio_ρ.1 h_ratio_σ.1 (ae_of_all _ h_dom) h_ratio_ρ.2.1 h_ratio_σ.2.1
    h_ratio_ρ.2.2 h_ratio_σ.2.2

/-- The Gaussian log-readout difference is integrable under the Gaussian sample law. -/
theorem integrable_gaussian_log_probe {p n : ℕ} (hp : 1 < p) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h_trace_ρ : ρ.trace = 1) (h_trace_σ : σ.trace = 1) :
    Integrable (fun x => |Real.log (gaussianProbeTrace σ x) - Real.log (gaussianProbeTrace ρ x)|)
      (law (Fin p × Fin n)) :=
  (gaussian_log_probe_integrable_and_bound hp ρ σ hρ hσ h_trace_ρ h_trace_σ).1

/-- The mean Gaussian log-readout bound with the exact constant of `lem:probe`. -/
theorem gaussian_log_probe {p n : ℕ} (hp : 1 < p) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h_trace_ρ : ρ.trace = 1) (h_trace_σ : σ.trace = 1) :
    (∫ x, |Real.log (gaussianProbeTrace σ x) - Real.log (gaussianProbeTrace ρ x)|
      ∂law (Fin p × Fin n)) ≤ ((p : ℝ) / (p - 1)) * Matrix.traceNorm (σ - ρ) :=
  (gaussian_log_probe_integrable_and_bound hp ρ σ hρ hσ h_trace_ρ h_trace_σ).2

end PEPSProofs

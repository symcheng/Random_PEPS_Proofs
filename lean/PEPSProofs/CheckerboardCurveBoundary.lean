import PEPSProofs.CheckerboardCurveEntries

/-! Nonnegative boundary correction for the signed Laplace integral in fd:eq:checker6spectral. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {v : I → ℝ} {t : ℝ}

open Filter

theorem cbCurve_signed_integral {f g F F' : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (hF : ∀ t, 0 ≤ t → F 0 ≤ F t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt F (F' t) t)
    (hl : ∀ t, 0 ≤ t → f t + F' t ≤ g t) :
    (∫ t in Set.Ioi 0, f t) ≤ ∫ t in Set.Ioi 0, g t := by
  rw [← sub_nonneg, ← integral_sub hg hf]
  refine ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 (hg.sub hf) tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  refine (sub_nonneg.mpr (hF b hb)).trans ?_
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := F') hb
  · exact fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hd t ht.1.le).hasDerivWithinAt
  · exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((hg.sub hf).mono_set Set.Ioc_subset_Ioi_self)
  · intro t ht
    exact le_sub_iff_add_le'.mpr (hl t ht.1.le)

variable {k : ℕ}

omit [Fintype I] in
theorem cbCurve_x_deriv (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (i : I) :
    ∃ a, HasDerivAt (fun r ↦ cbCurveX k v r i) a t ∧
      t * a = cbCurveX k v t i * (1 - cbCurveX k v t i) := by
  have hh := (hasDerivAt_id' t).div_const (k : ℝ)
  have hd := (hasDerivAt_const t (v i)).div ((hh.mul_const (v i)).const_add 1)
    (by have := hv i; positivity)
  refine ⟨_, hh.mul hd, ?_⟩
  simp only [cbCurveX, cbCurveWeight, div_eq_mul_inv, ← inv_pow]
  ring

theorem cbCurve_x_sums_deriv (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) :
    let x := cbCurveX k v t
    ∃ b c, HasDerivAt (fun r ↦ ∑ i, cbCurveX k v r i) b t ∧
      HasDerivAt (fun r ↦ cbCurveP (cbCurveX k v r)) c t ∧
      t * b = (∑ i, x i) - cbCurveP x ∧
      t * c = 2 * ((∑ i, x i) - cbCurveP x - cbCurveY x) := by
  intro x
  choose a ha he using cbCurve_x_deriv (k := k) hv ht
  have hb := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ ha i)
  have hc := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ (ha i).pow 2)
  refine ⟨_, _, hb, hc, ?_, ?_⟩
  · rw [mul_sum, cbCurveP, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [he]; unfold x; ring
  · rw [mul_sum, cbCurveP, cbCurveY, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold x
    linear_combination 2 * cbCurveX k v t i * he i

def cbCurveRowZ (k : ℕ) (v : I → ℝ) := checkerboardGaussianRayNormalizer (cbCurveRepeat k v)

theorem cbCurve_row_z_deriv (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) :
    ∃ e, HasDerivAt (cbCurveRowZ k v) e t ∧ t * e = -(k : ℝ) * (∑ i, cbCurveX k v t i) * cbCurveRowZ k v t := by
  have hw (i : Fin k × I) : 0 ≤ cbCurveRepeat k v i := div_nonneg (hv _) (Nat.cast_nonneg _)
  refine ⟨_, cbCurve_ray_deriv hw ht, ?_⟩
  change t * -(cbCurveRowZ k v t * cbCurveMean (cbCurveRepeat k v) t) = _
  rw [(cbCurve_repeat_weight hk v t).1]
  simp only [cbCurveMean, cbCurveX, ← mul_sum]
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

def cbCurveBoundaryCoord (k : ℕ) (v : I → ℝ) (i : I) (t : ℝ) :=
  let x := cbCurveX k v t
  t * cbCurveRowZ k v t * cbCurveBoundaryTerm k (∑ j, x j) (cbCurveP x) (x i)

theorem cbCurve_boundary_coord_deriv (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (i : I) :
    let x := cbCurveX k v t
    HasDerivAt (cbCurveBoundaryCoord k v i)
      (cbCurveRowZ k v t * cbCurveBoundarySlope k (∑ j, x j) (cbCurveP x) (cbCurveY x) (x i)) t := by
  intro x
  obtain ⟨a, ha, ea⟩ := cbCurve_x_deriv (k := k) hv ht i
  obtain ⟨b, c, hb, hc, eb, ec⟩ := cbCurve_x_sums_deriv (k := k) hv ht
  obtain ⟨e, he, ee⟩ := cbCurve_row_z_deriv hk hv ht
  have h := ((hasDerivAt_id' t).mul he).mul
    (ha.mul (((ha.const_sub 1).const_mul 3).add
      ((((hb.const_mul 2).add (hc.const_mul 3)).sub (hb.mul ha)).const_mul ((k : ℝ) / 6))))
  convert h using 1
  · rfl
  unfold cbCurveBoundarySlope cbCurveBoundaryTerm
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ee]
  linear_combination
    -cbCurveRowZ k v t * (3 * (1 - cbCurveX k v t i) + (k : ℝ) / 6 * (2 * (∑ j, cbCurveX k v t j) +
      3 * cbCurveP (cbCurveX k v t) - (∑ j, cbCurveX k v t j) * cbCurveX k v t i) +
      cbCurveX k v t i * (-3 - (k : ℝ) / 6 * (∑ j, cbCurveX k v t j))) * ea
    - cbCurveRowZ k v t * cbCurveX k v t i * ((k : ℝ) / 6) * (2 - cbCurveX k v t i) * eb
    - cbCurveRowZ k v t * cbCurveX k v t i * ((k : ℝ) / 6) * 3 * ec

def cbCurveRowBoundary (k : ℕ) (v d : I → ℝ) (t : ℝ) :=
  (1 - 1 / (k : ℝ) ^ 2) * ∑ i, cbCurveBoundaryCoord k v i t * d i ^ 2

theorem cbCurve_boundary_deriv (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (d : I → ℝ) (ht : 0 ≤ t) :
    HasDerivAt (cbCurveRowBoundary k v d)
      ((1 - 1 / (k : ℝ) ^ 2) * cbCurveRowZ k v t * cbCurveSlopeSum k (cbCurveX k v t) d) t := by
  have h := HasDerivAt.fun_sum (u := univ)
    (fun i _ ↦ (cbCurve_boundary_coord_deriv hk hv ht i).mul_const (d i ^ 2))
  convert h.const_mul ((1 - 1 / (k : ℝ) ^ 2)) using 1
  · rfl
  rw [mul_assoc, cbCurveSlopeSum, mul_sum]
  simp only [mul_assoc]

theorem cbCurve_row_z_nonneg (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) :
    0 ≤ cbCurveRowZ k v t := by
  exact cbCurve_normalizer_nonneg (fun i ↦ div_nonneg (hv _) (Nat.cast_nonneg k)) ht

theorem cbCurve_boundary_nonneg (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (d : I → ℝ) (ht : 0 ≤ t) :
    cbCurveRowBoundary k v d 0 ≤ cbCurveRowBoundary k v d t := by
  let : NeZero k := ⟨by omega⟩
  have h₀ : cbCurveRowBoundary k v d 0 = 0 := by simp [cbCurveRowBoundary, cbCurveBoundaryCoord]
  rw [h₀]
  let x := cbCurveX k v t
  have hx (i : I) : x i ∈ Set.Icc (0 : ℝ) 1 := (cbCurve_x_cov (k := k) hv ht i).2
  have hX : 0 ≤ ∑ i, x i := sum_nonneg fun i _ ↦ (hx i).1
  have hp : 0 ≤ cbCurveP x := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine mul_nonneg (cbCurve_row_factor hk) (sum_nonneg fun i _ ↦ ?_)
  refine mul_nonneg (mul_nonneg (mul_nonneg ht (cbCurve_row_z_nonneg (k := k) hv ht))
    (mul_nonneg (hx i).1 ?_)) (sq_nonneg _)
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hx i).2))
    (mul_nonneg (by positivity) (by linarith [mul_le_of_le_one_right hX (hx i).2]))

theorem cbCurve_radial_x (hk : 3 ≤ k) (v : I → ℝ) (t : ℝ) :
    cbCurveRadial k v t = (1 - 1 / (k : ℝ) ^ 2) * cbCurveRowZ k v t * (1 + k / 2 * cbCurveP (cbCurveX k v t)) := by
  simp only [cbCurveRadial, cbCurveRadialDensity, cbCurveP, cbCurveX, mul_pow, ← mul_sum,
    cbCurveRowZ]
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp
  ring

variable [DecidableEq I] {D : Matrix I I ℂ}

theorem cbCurve_density_gap (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (hD : D.IsHermitian) (hd : D.trace = 0)
    (ht : 0 ≤ t) :
    cbCurveRowDensity k v D t + (1 - 1 / (k : ℝ) ^ 2) * cbCurveRowZ k v t *
      cbCurveSlopeSum k (cbCurveX k v t) (fun i ↦ (D i i).re) ≤ cbCurveRadial k v t * ‖D‖ ^ 2 := by
  let : NeZero k := ⟨by omega⟩
  have hc : checkerboardRayCovariance v (t / k) = fun i ↦ 1 - cbCurveX k v t i := by
    exact funext fun i ↦ (cbCurve_x_cov (k := k) hv ht i).1
  have hx := fun i ↦ (cbCurve_x_cov (k := k) hv ht i).2
  rw [cbCurveRowDensity, cbCurveTilted, hc, cbCurve_entries hx hD hd, cbCurve_radial_x hk]
  change (1 - 1 / (k : ℝ) ^ 2) * cbCurveRowZ k v t * _ + _ ≤ _
  rw [← mul_add, mul_assoc ((1 - 1 / (k : ℝ) ^ 2) * cbCurveRowZ k v t)]
  exact mul_le_mul_of_nonneg_left (cbCurve_main_gap (by exact_mod_cast hk) hx hD)
    (mul_nonneg (cbCurve_row_factor hk) (cbCurve_row_z_nonneg hv ht))

/-- Single trace denominator for arbitrary row counts above four. No nonsingularity condition on the input. -/
theorem cbCurve_trace_one (hk : 4 < k) : CheckerboardCurveTraceOne I k := by
  intro S D hS hs hD hd
  let : NeZero k := ⟨by omega⟩
  have hk₃ : 3 ≤ k := by omega
  have ht' : ∑ i, hS.isHermitian.eigenvalues i = 1 := by
    simpa [hs, Complex.re_sum] using (congrArg Complex.re hS.isHermitian.trace_eq_sum_eigenvalues).symm
  obtain ⟨E, hE⟩ := cbCurve_eigenbasis hS
  obtain ⟨hp, ht, hh, hz⟩ := cbCurve_conjugate E hS hs hD hd
  rw [hE] at hp ht
  obtain ⟨hi, hi'⟩ := cbCurve_row_density_integral hk hS.eigenvalues_nonneg hp ht hh
  rw [cbCurve_rows_rotate E, hE, ← hi', ← cbWard_conjugate_norm E D, ← integral_mul_const]
  let d (i : I) := (cbWardConjugate E D i i).re
  exact cbCurve_signed_integral hi
    ((cbCurve_radial hk₃ hS.eigenvalues_nonneg ht' rfl).integrable.mul_const _)
    (fun _ h ↦ cbCurve_boundary_nonneg hk₃ hS.eigenvalues_nonneg d h)
    (fun _ h ↦ cbCurve_boundary_deriv hk₃ hS.eigenvalues_nonneg d h)
    (fun _ h ↦ cbCurve_density_gap hk₃ hS.eigenvalues_nonneg hh hz h)

theorem cbCurve_trace_one_six : CheckerboardCurveTraceOne I 6 :=
  cbCurve_trace_one (by decide)

end PEPSProofs.ReadoutBorn

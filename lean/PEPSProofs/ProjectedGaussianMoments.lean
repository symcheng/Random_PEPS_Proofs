import PEPSProofs.GaussianLogProbe
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Negative moments needed when a prescribed rank-one projection leaves a
single physical Gaussian row. -/

namespace PEPSProofs

open MeasureTheory QICLean.ComplexGaussian
open scoped Matrix ComplexOrder

private theorem integral_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {k : α → β} (h : MeasurePreserving k μ ν)
    {f : β → ℝ} (hf : Integrable f ν) : (∫ x, f (k x) ∂μ) = ∫ y, f y ∂ν := by
  have hs : AEStronglyMeasurable f (Measure.map k μ) := h.map_eq.symm ▸ hf.aestronglyMeasurable
  calc
    _ = ∫ y, f y ∂Measure.map k μ := (integral_map h.aemeasurable hs).symm
    _ = _ := by rw [h.map_eq]

private theorem lintegral_half_weighted_exp {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * Real.exp (-a * t))) =
      ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * Real.Gamma (1 / 2)) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) * Real.exp (-a * t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := a)
        (by norm_num) zero_lt_one ha)
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · congr 1
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by ring]
    simp only [neg_mul]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha, one_div,
      Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    congr 2
    norm_num
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_nonneg _)

private theorem integrableOn_half_weighted_reciprocal :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) * (1 + t)⁻¹) (Set.Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) * (1 + t)⁻¹) :=
    (measurable_id.pow_const _).mul ((measurable_const.add measurable_id).inv)
  have hs : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).1
  have ht : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply hs.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht'
    have hpos : 0 < t := ht'.1
    have hInv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hInv
  · apply ht.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht'
    have hpos : 0 < t := zero_lt_one.trans ht'
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ t ^ (-(1 / 2) : ℝ) * t⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hpos (by linarith)) (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring

private theorem gaussianColumnMean_laplace_le {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Sample (Fin p), ENNReal.ofReal (Real.exp (-gaussianColumnMean x * t)) ∂law (Fin p)) ≤
      ENNReal.ofReal (1 + t)⁻¹ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have ht' : -t / (p : ℝ) < 1 :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hpR.le).trans_lt zero_lt_one
  have h_exponent (x : Sample (Fin p)) :
      -gaussianColumnMean x * t = ∑ i : Fin p, (-t / p) * ‖coordinate i x‖ ^ 2 := by
    unfold gaussianColumnMean gaussianColumnEnergy
    rw [← Finset.mul_sum]
    ring
  simp_rw [h_exponent]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t / p) (fun _ ↦ ht'))
    (ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)),
    integral_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t / p) (fun _ ↦ ht'),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  apply ENNReal.ofReal_le_ofReal
  refine inv_anti₀ (by positivity) ?_
  have hh := one_add_mul_le_pow (show (-2 : ℝ) ≤ t / p from
    (by norm_num : (-2 : ℝ) ≤ 0).trans (div_nonneg ht.le hpR.le)) p
  rw [mul_comm (p : ℝ), div_mul_cancel₀ _ hpR.ne'] at hh
  simpa only [neg_div, sub_neg_eq_add] using hh

/-- The same bound works for every positive row rank, including rank one. -/
theorem gaussianColumn_inverse_half_integrable {p : ℕ} (hp : 0 < p) :
    Integrable (fun x : Sample (Fin p) ↦ gaussianColumnMean x ^ (-(1 / 2) : ℝ)) (law (Fin p)) := by
  let g := Real.Gamma (1 / 2)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by norm_num)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : Measurable (gaussianColumnMean : Sample (Fin p) → ℝ) := by
    unfold gaussianColumnMean gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  have hpos : ∀ᵐ x ∂law (Fin p), 0 < gaussianColumnMean x :=
    (gaussianColumnEnergy_ae_pos hp).mono (fun _ h ↦ div_pos h hpR)
  have hnn : ∀ᵐ x ∂law (Fin p), 0 ≤ gaussianColumnMean x ^ (-(1 / 2) : ℝ) :=
    hpos.mono (fun _ h ↦ Real.rpow_nonneg h.le _)
  refine (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const _).aestronglyMeasurable hnn).mp ?_
  have hbound : (∫⁻ x : Sample (Fin p),
      ENNReal.ofReal (gaussianColumnMean x ^ (-(1 / 2) : ℝ) * g) ∂law (Fin p)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * (1 + t)⁻¹) := by
    calc
      _ = ∫⁻ x : Sample (Fin p), (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * Real.exp (-gaussianColumnMean x * t))) ∂law (Fin p) := by
        apply lintegral_congr_ae
        filter_upwards [hpos] with x hx
        exact (lintegral_half_weighted_exp hx).symm
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : Sample (Fin p),
          ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * Real.exp (-gaussianColumnMean x * t)) ∂law (Fin p) := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        exact ((measurable_snd.pow_const _).mul ((hm.comp measurable_fst).neg.mul measurable_snd).exp).ennreal_ofReal
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        have hw := Real.rpow_nonneg (Set.mem_Ioi.mp ht).le (-(1 / 2) : ℝ)
        simp_rw [ENNReal.ofReal_mul hw]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact gaussianColumnMean_laplace_le hp (Set.mem_Ioi.mp ht)
  have hfin := (lintegral_ofReal_ne_top_iff_integrable
    integrableOn_half_weighted_reciprocal.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht' := Set.mem_Ioi.mp ht
      positivity)).mpr integrableOn_half_weighted_reciprocal
  intro htop
  have hge : (∫⁻ x : Sample (Fin p), ENNReal.ofReal (gaussianColumnMean x ^ (-(1 / 2) : ℝ) * g)
      ∂law (Fin p)) = ⊤ := by
    simp_rw [mul_comm _ g, ENNReal.ofReal_mul hg.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hg).ne']
  exact hfin (top_le_iff.mp (hge ▸ hbound))

private theorem gaussianDiagonalProbe_negHalf {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 0 < p) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) :
    let f := fun x : ι → Sample (Fin p) ↦ gaussianDiagonalProbe w x ^ (-(1 / 2) : ℝ)
    Integrable f (gaussianColumnsLaw ι p) ∧
      (∫ x, f x ∂gaussianColumnsLaw ι p) ≤ ((Fintype.card ι : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) *
        ∫ x : Sample (Fin p), gaussianColumnMean x ^ (-(1 / 2) : ℝ) ∂law (Fin p) := by
  classical
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ w hn
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let k := ((Fintype.card ι : ℝ)⁻¹) ^ (-(1 / 2) : ℝ)
  have hj' : (Fintype.card ι : ℝ)⁻¹ ≤ w j := by
    rw [← one_div, div_le_iff₀ hcard, ← hmass]
    exact (Finset.sum_le_sum (fun i hi ↦ hmax i hi)).trans_eq (by simp [mul_comm])
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hcol : ∀ᵐ x ∂law (Fin p), 0 < gaussianColumnMean x :=
    (gaussianColumnEnergy_ae_pos hp).mono (fun _ h ↦ div_pos h hp₀)
  have hpos := (measurePreserving_eval (fun _ : ι ↦ law (Fin p)) j).quasiMeasurePreserving.ae hcol
  have hm : Measurable (gaussianDiagonalProbe (p := p) w) := by
    unfold gaussianDiagonalProbe gaussianColumnMean gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  let ν := gaussianColumnsLaw ι p
  let q := fun x : ι → Sample (Fin p) ↦ k * gaussianColumnMean (x j) ^ (-(1 / 2) : ℝ)
  have heval : MeasurePreserving (fun x : ι → Sample (Fin p) ↦ x j) ν (law (Fin p)) :=
    measurePreserving_eval _ j
  have hq : Integrable q ν :=
    heval.integrable_comp_of_integrable ((gaussianColumn_inverse_half_integrable hp).const_mul k)
  have hd : ∀ᵐ x ∂ν, gaussianDiagonalProbe w x ^ (-(1 / 2) : ℝ) ≤ q x := by
    filter_upwards [hpos] with x hx
    have hx' : 0 < gaussianColumnMean (x j) := hx
    have hone := mul_pos (inv_pos.mpr hcard) hx'
    have hbase : (Fintype.card ι : ℝ)⁻¹ * gaussianColumnMean (x j) ≤ gaussianDiagonalProbe w x := by
      refine (mul_le_mul_of_nonneg_right hj' hx'.le).trans ?_
      unfold gaussianDiagonalProbe
      exact Finset.single_le_sum (f := fun i ↦ w i * gaussianColumnMean (x i)) (fun i _ ↦ mul_nonneg (hw i) (by
        unfold gaussianColumnMean gaussianColumnEnergy
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp₀.le)) hj
    exact (Real.rpow_le_rpow_of_nonpos hone hbase (by norm_num)).trans_eq
      (Real.mul_rpow (inv_nonneg.mpr hcard.le) hx'.le)
  have hf₀ (x : ι → Sample (Fin p)) : 0 ≤ gaussianDiagonalProbe w x ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_nonneg
    unfold gaussianDiagonalProbe gaussianColumnMean gaussianColumnEnergy
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg p))
  have hf := hq.mono' (hm.pow_const _).aestronglyMeasurable
    (hd.mono fun x hx ↦ (Real.norm_of_nonneg (hf₀ x)).symm ▸ hx)
  refine ⟨hf, (integral_mono_ae hf hq hd).trans_eq ?_⟩
  exact (integral_preserving heval ((gaussianColumn_inverse_half_integrable hp).const_mul k)).trans
    (integral_const_mul _ _)

/-- Uniform negative half moment for every density, including singular
densities, and every positive physical rank. -/
theorem gaussianProbeTrace_inverse_half_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 0 < p) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    let f := fun x : Sample (Fin p × ι) ↦ gaussianProbeTrace ρ x ^ (-(1 / 2) : ℝ)
    Integrable f (law (Fin p × ι)) ∧
      (∫ x, f x ∂law (Fin p × ι)) ≤ ((Fintype.card ι : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) *
        ∫ x : Sample (Fin p), gaussianColumnMean x ^ (-(1 / 2) : ℝ) ∂law (Fin p) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let w := hρ.isHermitian.eigenvalues
  have hD : (U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hmass : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    simpa [htrace, Complex.re_sum, w] using h.symm
  obtain ⟨hint, hbound⟩ := gaussianDiagonalProbe_negHalf hp w hρ.eigenvalues_nonneg hmass
  let e := (gaussianArrayColumns_measurePreserving (ι := ι) p).comp (gaussianRotateRows_measurePreserving p U)
  let g := fun x : ι → Sample (Fin p) ↦ gaussianDiagonalProbe w x ^ (-(1 / 2) : ℝ)
  have hread (x : Sample (Fin p × ι)) :
      gaussianProbeTrace ρ x ^ (-(1 / 2) : ℝ) = g (gaussianArrayColumns (gaussianRotateRows p U x)) := by
    have h := gaussianProbeTrace_conjugate U ρ x
    rw [hD, gaussianProbeTrace_diagonal] at h
    exact congrArg (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) h.symm
  simp_rw [hread]
  exact ⟨e.integrable_comp_of_integrable hint, (integral_preserving e hint).trans_le hbound⟩

end PEPSProofs

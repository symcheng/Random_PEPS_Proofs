import PEPSProofs.ReadoutWishartAlignment
import Mathlib.MeasureTheory.Integral.Prod

/-! The positive inverse fourth moment of the two-row Wishart endpoint.
Conditioning on the first row requires no measurable choice of rotation. -/

open MeasureTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem seedEnergy_nonneg {p : ℕ} (x : Sample (Fin p)) : 0 ≤ gaussianColumnEnergy x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem seedEnergy_measurable (p : ℕ) : Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  have h : (gaussianColumnEnergy : Sample (Fin p) → ℝ) = fun x ↦ ‖x‖ ^ 2 / 2 := by
    funext x
    linarith [seedRow_norm_sq x]
  rw [h]
  fun_prop

private theorem integrable_fourth_one_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ f x ^ 4) μ) : Integrable (fun x ↦ (1 + f x) ^ 4) μ := by
  have h₁ : Integrable (fun x ↦ 8 * (1 + f x ^ 4)) μ :=
    ((integrable_const 1).add hint).const_mul _
  have hm' : Measurable (fun x ↦ (1 + f x) ^ 4) := (measurable_const.add hm).pow_const _
  refine h₁.mono' hm'.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h_left : 0 ≤ 1 + f x := by linarith [hf x]
  rw [Real.norm_of_nonneg (pow_nonneg h_left _)]
  calc
    (1 + f x) ^ 4 = ((1 + f x) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (1 + f x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (1 - f x)]) _
    _ = 4 * (1 + f x ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (1 + f x ^ 4)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - f x ^ 2)]) (by norm_num)
    _ = _ := by ring

theorem seedInverseEnergy_integrable {p : ℕ} (hp : 4 < p) :
    Integrable (fun x : Sample (Fin p) ↦ (‖x‖ ^ 2)⁻¹ ^ 4) (law (Fin p)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h_scale (x : Sample (Fin p)) : ‖x‖ ^ 2 = (2 * (p : ℝ)) * gaussianColumnMean x := by
    rw [seedRow_norm_sq, gaussianColumnMean]
    field_simp
  let f (x : Sample (Fin p)) := (gaussianColumnMean x ^ 4)⁻¹
  have hf : Integrable f (law (Fin p)) := (gaussianColumn_inverse_fourth hp).1
  have h (x : Sample (Fin p)) : (‖x‖ ^ 2)⁻¹ ^ 4 = ((2 * (p : ℝ)) ^ 4)⁻¹ * f x := by
    simp only [h_scale, mul_inv_rev, mul_pow, inv_pow, f]
    ring
  simp_rw [h]
  exact hf.const_mul _

private theorem seedHeadFourth_integrable :
    Integrable (fun x : Sample (Fin 1) ↦ (1 + 2 * gaussianColumnEnergy x) ^ 4) (law (Fin 1)) := by
  apply integrable_fourth_one_add
  · exact (seedEnergy_measurable 1).const_mul _
  · exact fun x ↦ mul_nonneg (by norm_num) (seedEnergy_nonneg x)
  · have h := (memLp_coordinate (0 : Fin 1) 8 (by norm_num)).integrable_norm_rpow (by norm_num)
    simp only [gaussianColumnEnergy, Fin.sum_univ_one]
    have h' : Integrable (fun x : Sample (Fin 1) ↦ ‖coordinate 0 x‖ ^ (8 : ℕ)) (law (Fin 1)) := by
      simpa using h
    simpa only [mul_pow, ← pow_mul, show (2 : ℕ) * 4 = 8 by decide, show (2 : ℝ) ^ 4 = 16 by norm_num] using
      h'.const_mul 16

private theorem seedTailFourth_integrable {p : ℕ} (hp : 4 < p) :
    Integrable (fun x : Sample (Fin p) ↦ (1 + (2 * gaussianColumnEnergy x)⁻¹) ^ 4) (law (Fin p)) := by
  simp_rw [← seedRow_norm_sq]
  apply integrable_fourth_one_add
  · exact ((continuous_norm.pow 2).measurable).inv
  · exact fun x ↦ inv_nonneg.mpr (sq_nonneg _)
  · exact seedInverseEnergy_integrable hp

private def seedSecondRowWeight {n : ℕ} (y : Sample (Fin (n + 1))) : ℝ :=
  (1 + (seedTailEnergy y)⁻¹) ^ 4 * (1 + seedHeadEnergy y) ^ 4

private theorem seedSecondRowWeight_nonneg {n : ℕ} (y : Sample (Fin (n + 1))) : 0 ≤ seedSecondRowWeight y := by
  unfold seedSecondRowWeight
  positivity

private theorem seedSecondRowWeight_integrable {n : ℕ} (hn : 4 < n) :
    Integrable (seedSecondRowWeight (n := n)) (law (Fin (n + 1))) := by
  let f (x : Sample (Fin n)) := (1 + (2 * gaussianColumnEnergy x)⁻¹) ^ 4
  let g (x : Sample (Fin 1)) := (1 + 2 * gaussianColumnEnergy x) ^ 4
  let H (z : Sample (Fin n) × Sample (Fin 1)) := f z.1 * g z.2
  have hH : Integrable H ((law (Fin n)).prod (law (Fin 1))) :=
    (seedTailFourth_integrable hn).mul_prod seedHeadFourth_integrable
  exact ((seedRowSplit_measurePreserving n).integrable_comp hH.aestronglyMeasurable).mpr hH

private theorem seedTailEnergy_ae_pos {n : ℕ} (hn : 0 < n) :
    ∀ᵐ y ∂law (Fin (n + 1)), 0 < seedTailEnergy y := by
  have h : ∀ᵐ x ∂law (Fin n), 0 < 2 * gaussianColumnEnergy x :=
    (gaussianColumnEnergy_ae_pos hn).mono fun _ hx ↦ mul_pos (by norm_num) hx
  exact (Measure.quasiMeasurePreserving_fst.comp (seedRowSplit_measurePreserving n).quasiMeasurePreserving).ae h

private theorem seedRow_norm_ae_pos {p : ℕ} (hp : 0 < p) : ∀ᵐ x ∂law (Fin p), 0 < ‖x‖ := by
  filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
  have h_energy := seedRow_norm_sq x
  by_contra! h
  rw [le_antisymm h (norm_nonneg _), zero_pow (by norm_num)] at h_energy
  linarith

private theorem seedTraceInv_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ((a + b + c) / (a * c)) ^ 4 ≤ (1 + a⁻¹) ^ 4 * ((1 + c⁻¹) ^ 4 * (1 + b) ^ 4) := by
  have h_rewrite : (a + b + c) / (a * c) = a⁻¹ + c⁻¹ + b * a⁻¹ * c⁻¹ := by
    field_simp
    ring
  have h_diff : (1 + a⁻¹) * ((1 + c⁻¹) * (1 + b)) - (a⁻¹ + c⁻¹ + b * a⁻¹ * c⁻¹) =
      1 + b + a⁻¹ * b + c⁻¹ * b + a⁻¹ * c⁻¹ := by ring
  have h_le : (a + b + c) / (a * c) ≤ (1 + a⁻¹) * ((1 + c⁻¹) * (1 + b)) := by
    rw [h_rewrite]
    exact sub_nonneg.mp (h_diff ▸ (by positivity))
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h_le 4

private theorem seedWishartDet_measurable (n : ℕ) :
    Measurable (fun z : Sample (Fin n) × Sample (Fin n) ↦ seedWishartDet z.1 z.2) := by
  unfold seedWishartDet
  have h₁ : Continuous (fun z : Sample (Fin n) × Sample (Fin n) ↦ sampleEquiv z.1) :=
    (sampleEquiv (ι := Fin n)).continuous.comp continuous_fst
  have h₂ : Continuous (fun z : Sample (Fin n) × Sample (Fin n) ↦ sampleEquiv z.2) :=
    (sampleEquiv (ι := Fin n)).continuous.comp continuous_snd
  fun_prop

theorem seedWishartInvTrace_measurable (n : ℕ) :
    Measurable (fun z : Sample (Fin n) × Sample (Fin n) ↦ seedWishartInvTrace z.1 z.2) :=
  (show Measurable (fun z : Sample (Fin n) × Sample (Fin n) ↦ seedWishartTrace z.1 z.2) from by
    unfold seedWishartTrace
    fun_prop).div (seedWishartDet_measurable n)

private theorem seedWishart_slice_lintegral_bound {n : ℕ} (hn : 0 < n)
    (x : Sample (Fin (n + 1))) (hx : 0 < ‖x‖) :
    (∫⁻ y, ENNReal.ofReal (seedWishartInvTrace x y ^ 4) ∂law (Fin (n + 1))) ≤
      ENNReal.ofReal ((1 + (‖x‖ ^ 2)⁻¹) ^ 4) * ∫⁻ y, ENNReal.ofReal (seedSecondRowWeight y) ∂law (Fin (n + 1)) := by
  obtain ⟨U, h_align⟩ := exists_rotateSeedRow_aligned x hx
  let z := rotateSeedRow U x
  have h_map : Measurable (fun y ↦ ENNReal.ofReal (seedWishartInvTrace z y ^ 4)) := by
    have h_pair : Measurable (fun y : Sample (Fin (n + 1)) ↦ (z, y)) := measurable_const.prodMk measurable_id
    exact (((seedWishartInvTrace_measurable (n + 1)).comp h_pair).pow_const 4).ennreal_ofReal
  have h_lin : (∫⁻ y, ENNReal.ofReal (seedWishartInvTrace x y ^ 4) ∂law (Fin (n + 1))) =
      ∫⁻ y, ENNReal.ofReal (seedWishartInvTrace z y ^ 4) ∂law (Fin (n + 1)) := by
    calc
      _ = ∫⁻ y, ENNReal.ofReal (seedWishartInvTrace z (rotateSeedRow U y) ^ 4) ∂law (Fin (n + 1)) := by
        simp only [z, seedWishartInvTrace_joint_rotate]
      _ = _ := (rotateSeedRow_measurePreserving U).lintegral_comp h_map
  rw [h_lin]
  have hC : 0 ≤ (1 + (‖x‖ ^ 2)⁻¹) ^ 4 := by positivity
  have h_weight_meas : Measurable (fun y : Sample (Fin (n + 1)) ↦ seedSecondRowWeight y) := by
    unfold seedSecondRowWeight seedTailEnergy seedHeadEnergy
    have hf := ((seedEnergy_measurable n).comp (seedRowSplit_measurePreserving n).measurable.fst).const_mul (2 : ℝ)
    have hg := ((seedEnergy_measurable 1).comp (seedRowSplit_measurePreserving n).measurable.snd).const_mul (2 : ℝ)
    exact ((measurable_const.add hf.inv).pow_const 4).mul ((measurable_const.add hg).pow_const 4)
  rw [← lintegral_const_mul _ h_weight_meas.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [seedTailEnergy_ae_pos hn] with y hy
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have h_head : 0 ≤ seedHeadEnergy y := mul_nonneg (by norm_num) (seedEnergy_nonneg _)
  have h_align' : sampleEquiv z = (‖z‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
    simpa only [z, LinearIsometryEquiv.norm_map] using h_align
  rw [seedWishartInvTrace_aligned z y h_align']
  simpa only [seedSecondRowWeight, z, LinearIsometryEquiv.norm_map] using
    seedTraceInv_bound (sq_pos_of_pos hx) h_head hy

/-- The raw Gram of two independent standard complex Gaussian rows is
positive definite almost surely and its inverse trace has finite fourth
moment when the common row length is at least six. -/
theorem seedWishart_inverse_trace_fourth {n : ℕ} (hn : 4 < n) :
    (∀ᵐ z ∂(law (Fin (n + 1))).prod (law (Fin (n + 1))), 0 < seedWishartDet z.1 z.2) ∧
      Integrable (fun z : Sample (Fin (n + 1)) × Sample (Fin (n + 1)) ↦ seedWishartInvTrace z.1 z.2 ^ 4)
        ((law (Fin (n + 1))).prod (law (Fin (n + 1)))) := by
  let μ := law (Fin (n + 1))
  have hn0 : 0 < n := by omega
  have hdet : ∀ᵐ z ∂μ.prod μ, 0 < seedWishartDet z.1 z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (seedWishartDet_measurable (n + 1)))]
    filter_upwards [seedRow_norm_ae_pos (by omega : 0 < n + 1)] with x hx
    obtain ⟨U, h_align⟩ := exists_rotateSeedRow_aligned x hx
    have htail := (rotateSeedRow_measurePreserving U).quasiMeasurePreserving.ae (seedTailEnergy_ae_pos hn0)
    filter_upwards [htail] with y hy
    have h_align' : sampleEquiv (rotateSeedRow U x) = (‖rotateSeedRow U x‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
      simpa only [LinearIsometryEquiv.norm_map] using h_align
    rw [← seedWishartDet_joint_rotate U x y, seedWishartDet_aligned _ _ h_align', LinearIsometryEquiv.norm_map]
    exact mul_pos (sq_pos_of_pos hx) hy
  refine ⟨hdet, ?_⟩
  let f (z : Sample (Fin (n + 1)) × Sample (Fin (n + 1))) := seedWishartInvTrace z.1 z.2 ^ 4
  have hm : Measurable f := (seedWishartInvTrace_measurable (n + 1)).pow_const 4
  have h0 : 0 ≤ᵐ[μ.prod μ] f := ae_of_all _ fun z ↦ by unfold f; positivity
  change Integrable f (μ.prod μ)
  rw [← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  let C := ∫⁻ y, ENNReal.ofReal (seedSecondRowWeight y) ∂μ
  have hC : C < ∞ := by
    unfold C
    rw [← ofReal_integral_eq_lintegral_ofReal (seedSecondRowWeight_integrable hn)
      (ae_of_all _ seedSecondRowWeight_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hB : (∫⁻ x, ENNReal.ofReal ((1 + (‖x‖ ^ 2)⁻¹) ^ 4) ∂μ) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (by
      simpa only [← seedRow_norm_sq] using seedTailFourth_integrable (show 4 < n + 1 by omega))
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have h_le : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂μ ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal ((1 + (‖x‖ ^ 2)⁻¹) ^ 4) * C ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [seedRow_norm_ae_pos (by omega : 0 < n + 1)] with x hx
    exact seedWishart_slice_lintegral_bound hn0 x hx
  apply ne_of_lt (h_le.trans_lt ?_)
  have h_meas : Measurable (fun x : Sample (Fin (n + 1)) ↦ ENNReal.ofReal ((1 + (‖x‖ ^ 2)⁻¹) ^ 4)) :=
    ((measurable_const.add ((continuous_norm.pow 2).measurable.inv)).pow_const 4).ennreal_ofReal
  rw [lintegral_mul_const'' C h_meas.aemeasurable]
  exact ENNReal.mul_lt_top hB hC

end PEPSProofs.ReadoutBorn

import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic

/-! A rational upper certificate for the normalized Gamma integral in
the signed checkerboard estimate, with its decreasing Laplace-ray tilt. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace PEPSProofs.ReadoutBorn

noncomputable section

private abbrev gammaThree := gammaMeasure 3 1

private theorem gammaThree_pdf {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal 3 1 x = x ^ 2 / 2 * Real.exp (-x) := by
  have hΓ : Real.Gamma 3 = 2 := by
    simp
  rw [gammaPDFReal, ite_eq_left hx, hΓ, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  rw [Real.one_rpow, one_mul]
  ring

private def halfLineMoment (n : ℕ) (x : ℝ) : ℝ := x ^ n * Real.exp (-x)

private theorem halfLineMoment_integrable (n : ℕ) :
    IntegrableOn (halfLineMoment n) (Ioi (0 : ℝ)) := by
  change IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-x)) (Ioi 0)
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one zero_lt_one

private theorem halfLineMoment_integral (n : ℕ) :
    (∫ x in Ioi 0, halfLineMoment n x) = n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
    (by positivity) zero_lt_one
  simpa only [halfLineMoment, add_sub_cancel_right, Real.rpow_natCast, one_mul,
    Real.one_rpow, div_one, Real.Gamma_nat_eq_factorial] using h

/-- The excess above a nonnegative threshold under the normalized
shape-three, unit-rate Gamma law. -/
theorem checkerboard_gammaThree_positivePart (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦ max (x - a) 0) gammaThree ∧
      (∫ x : ℝ, max (x - a) 0 ∂gammaThree) = Real.exp (-a) * (a ^ 2 / 2 + 2 * a + 3) := by
  let f (x : ℝ) := gammaPDFReal 3 1 x * max (x - a) 0
  let e := MeasurableEquiv.addLeft a
  let g (x : ℝ) := Real.exp (-a) / 2 *
    (halfLineMoment 3 x + (2 * a) * halfLineMoment 2 x + a ^ 2 * halfLineMoment 1 x)
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume a
  have hePre : e ⁻¹' Ioi a = Ioi 0 := by
    ext x
    change (a < a + x) ↔ 0 < x
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hShift : ∀ x ∈ Ioi (0 : ℝ), (f ∘ e) x = g x := by
    intro x hx
    have hx' : 0 < x := hx
    have hax : 0 ≤ a + x := add_nonneg ha hx'.le
    change gammaPDFReal 3 1 (a + x) * max (a + x - a) 0 = g x
    rw [show a + x - a = x by ring, max_eq_left hx'.le, gammaThree_pdf hax,
      neg_add, Real.exp_add]
    simp only [g, halfLineMoment]
    ring
  have hiG : IntegrableOn g (Ioi (0 : ℝ)) :=
    (((halfLineMoment_integrable 3).add ((halfLineMoment_integrable 2).const_mul (2 * a))).add
      ((halfLineMoment_integrable 1).const_mul (a ^ 2))).const_mul _
  have hiF : IntegrableOn f (Ioi a) := by
    apply (he.integrableOn_comp_preimage e.measurableEmbedding).mp
    rw [hePre]
    exact hiG.congr_fun (fun _ hx ↦ (hShift _ hx).symm) measurableSet_Ioi
  have hzero : ∀ x ∉ Ioi a, f x = 0 := by
    intro x hx
    change gammaPDFReal 3 1 x * max (x - a) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero]
  have hiU : Integrable f := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hiF
    refine hiF.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioi a
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, hzero x hx]
  have hm : Measurable (gammaPDF 3 1) := (measurable_gammaPDFReal 3 1).ennreal_ofReal
  have hFinite : ∀ᵐ x ∂volume, gammaPDF 3 1 x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hdensity : ∀ x, (gammaPDF 3 1 x).toReal = gammaPDFReal 3 1 x := fun x ↦
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) zero_lt_one x)
  refine ⟨?_, ?_⟩
  · change Integrable (fun x : ℝ ↦ max (x - a) 0) (volume.withDensity (gammaPDF 3 1))
    rw [integrable_withDensity_iff_integrable_smul' hm hFinite]
    simpa only [hdensity, smul_eq_mul] using hiU
  · change (∫ x : ℝ, max (x - a) 0 ∂volume.withDensity (gammaPDF 3 1)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm hFinite]
    simp only [hdensity, smul_eq_mul]
    change (∫ x, f x) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← he.setIntegral_preimage_emb e.measurableEmbedding f (Ioi a), hePre]
    have hSubstitution : (∫ x in Ioi 0, f (e x)) = ∫ x in Ioi 0, g x :=
      setIntegral_congr_fun measurableSet_Ioi hShift
    rw [hSubstitution]
    simp only [g, integral_const_mul]
    have hi₂ := (halfLineMoment_integrable 2).const_mul (2 * a)
    have hi₁ := (halfLineMoment_integrable 1).const_mul (a ^ 2)
    have hFirst : (∫ x in Ioi 0, halfLineMoment 3 x + (2 * a) * halfLineMoment 2 x) =
        (∫ x in Ioi 0, halfLineMoment 3 x) + ∫ x in Ioi 0, (2 * a) * halfLineMoment 2 x :=
      integral_add (halfLineMoment_integrable 3) hi₂
    have hAll : (∫ x in Ioi 0, halfLineMoment 3 x + (2 * a) * halfLineMoment 2 x +
          a ^ 2 * halfLineMoment 1 x) =
        (∫ x in Ioi 0, halfLineMoment 3 x + (2 * a) * halfLineMoment 2 x) +
          ∫ x in Ioi 0, a ^ 2 * halfLineMoment 1 x :=
      integral_add ((halfLineMoment_integrable 3).add hi₂) hi₁
    rw [hAll, hFirst, integral_const_mul, integral_const_mul, halfLineMoment_integral,
      halfLineMoment_integral, halfLineMoment_integral]
    norm_num [Nat.factorial]
    ring

private theorem gammaThree_nonneg : ∀ᵐ x ∂gammaThree, 0 ≤ x := by
  change ∀ᵐ x ∂volume.withDensity (gammaPDF 3 1), 0 ≤ x
  have hm : Measurable (gammaPDF 3 1) := (measurable_gammaPDFReal 3 1).ennreal_ofReal
  exact (ae_withDensity_iff hm).2 (ae_of_all _ fun x hx ↦ le_of_not_gt fun h ↦ hx (gammaPDF_of_neg h))

private theorem gammaThree_mean : Integrable (fun x : ℝ ↦ x) gammaThree ∧
    (∫ x : ℝ, x ∂gammaThree) = 3 := by
  have hEq : (fun x : ℝ ↦ max (x - 0) 0) =ᵐ[gammaThree] fun x ↦ x :=
    gammaThree_nonneg.mono fun x hx ↦ by simp [max_eq_left hx]
  obtain ⟨hi, he⟩ := checkerboard_gammaThree_positivePart 0 le_rfl
  exact ⟨hi.congr hEq, (integral_congr_ae hEq).symm.trans (by simpa using he)⟩

private def knotTwice : Fin 17 → ℕ :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 24]

private def knot (i : Fin 17) : ℚ := (knotTwice i : ℚ) / 2

private def vertexHeight (i : Fin 17) : ℚ :=
  (![20000, 20616, 22361, 25000, 28285, 32016, 36056, 40312, 44722,
    49245, 53852, 58524, 63246, 72802, 82463, 101981, 121656] i : ℚ) / 10000

private def chordSlope (i : Fin 17) : ℚ :=
  if h : i.val < 16 then
    let j : Fin 16 := ⟨i.val, h⟩
    (vertexHeight j.succ - vertexHeight i) / (knot j.succ - knot i)
  else 1

private def slopeJump (i : Fin 16) : ℚ := chordSlope i.succ - chordSlope i.castSucc

private def precedingJumps (j : Fin 17) : Finset (Fin 16) :=
  Finset.univ.filter (fun i ↦ i.val < j.val)

private def affineSlope (j : Fin 17) : ℚ :=
  chordSlope 0 + ∑ i ∈ precedingJumps j, slopeJump i

private def affineOffset (j : Fin 17) : ℚ :=
  2 - ∑ i ∈ precedingJumps j, slopeJump i * knot i.succ

private theorem slopeJump_nonneg : ∀ i : Fin 16, 0 ≤ slopeJump i := by decide +kernel

private theorem affine_left_facts : ∀ j : Fin 17,
    0 ≤ affineOffset j ∧ 0 ≤ affineSlope j ∧ affineSlope j ≤ 1 ∧
      knot j ^ 2 + 4 ≤ (affineOffset j + affineSlope j * knot j) ^ 2 := by
  decide +kernel

private theorem affine_right_facts : ∀ j : Fin 16,
    knot j.castSucc < knot j.succ ∧
      knot j.succ ^ 2 + 4 ≤
        (affineOffset j.castSucc + affineSlope j.castSucc * knot j.succ) ^ 2 := by
  decide +kernel

private theorem lastSlope : affineSlope 16 = 1 := by decide +kernel

private def gammaMajorant (x : ℝ) : ℝ :=
  2 + (chordSlope 0 : ℝ) * x +
    ∑ i : Fin 16, (slopeJump i : ℝ) * max (x - (knot i.succ : ℝ)) 0

private theorem affine_le_majorant (j : Fin 17) (x : ℝ) :
    (affineOffset j : ℝ) + (affineSlope j : ℝ) * x ≤ gammaMajorant x := by
  have hJump (i : Fin 16) : (0 : ℝ) ≤ (slopeJump i : ℝ) := by exact_mod_cast slopeJump_nonneg i
  have hSum :
      (∑ i ∈ precedingJumps j, (slopeJump i : ℝ) * (x - (knot i.succ : ℝ))) ≤
        ∑ i : Fin 16, (slopeJump i : ℝ) * max (x - (knot i.succ : ℝ)) 0 := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ (0 : ℝ)) (hJump i)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      mul_nonneg (hJump i) (le_max_right _ _)
  calc
    _ = 2 + (chordSlope 0 : ℝ) * x +
        ∑ i ∈ precedingJumps j, (slopeJump i : ℝ) * (x - (knot i.succ : ℝ)) := by
      simp only [affineOffset, affineSlope, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_ofNat,
        Rat.cast_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    _ ≤ _ := add_le_add_right hSum _

private theorem radical_le_chord {a b u v x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (ha : a ^ 2 + 4 ≤ (u + v * a) ^ 2) (hb : b ^ 2 + 4 ≤ (u + v * b) ^ 2) :
    Real.sqrt (x ^ 2 + 4) ≤ u + v * x := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have he :
      (u + v * x) ^ 2 - (x ^ 2 + 4) =
        (((u + v * a) ^ 2 - (a ^ 2 + 4)) * (b - x) +
          ((u + v * b) ^ 2 - (b ^ 2 + 4)) * (x - a)) / (b - a) +
          (1 - v ^ 2) * (x - a) * (b - x) := by
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hv₂ : v ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv₁), hv₁]
  have hnonneg : 0 ≤ (u + v * x) ^ 2 - (x ^ 2 + 4) := by
    rw [he]
    exact add_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hxb))
        (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hax))) (sub_pos.mpr hab).le)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv₂) (sub_nonneg.mpr hax)) (sub_nonneg.mpr hxb))
  linarith

private theorem radical_le_majorant {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ 2 + 4) ≤ gammaMajorant x := by
  have onInterval (i : Fin 16) (hl : (knot i.castSucc : ℝ) ≤ x) (hr : x ≤ (knot i.succ : ℝ)) :
      Real.sqrt (x ^ 2 + 4) ≤ gammaMajorant x := by
    obtain ⟨hu, hv, hv₁, ha⟩ := affine_left_facts i.castSucc
    obtain ⟨hab, hb⟩ := affine_right_facts i
    refine (radical_le_chord (u := (affineOffset i.castSucc : ℝ)) (v := (affineSlope i.castSucc : ℝ))
      (by exact_mod_cast hab) hl hr hx (by exact_mod_cast hu)
      (by exact_mod_cast hv) (by exact_mod_cast hv₁) (by exact_mod_cast ha) (by exact_mod_cast hb)).trans ?_
    exact affine_le_majorant i.castSucc x
  by_cases hEnd : (knot 16 : ℝ) ≤ x
  · have hs : (affineSlope 16 : ℝ) = 1 := by exact_mod_cast lastSlope
    have hu : (0 : ℝ) ≤ (affineOffset 16 : ℝ) := by exact_mod_cast (affine_left_facts 16).1
    have ha : (knot 16 : ℝ) ^ 2 + 4 ≤
        ((affineOffset 16 : ℝ) + (affineSlope 16 : ℝ) * (knot 16 : ℝ)) ^ 2 := by
      exact_mod_cast (affine_left_facts 16).2.2.2
    rw [hs, one_mul] at ha
    refine le_trans ?_ (affine_le_majorant 16 x)
    rw [hs, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg hu hx, by nlinarith only [ha, mul_nonneg hu (sub_nonneg.mpr hEnd)]⟩
  · have hEx : ∃ n : ℕ, ∃ hn : n < 17, x ≤ (knot ⟨n, hn⟩ : ℝ) :=
      ⟨16, by decide, (lt_of_not_ge hEnd).le⟩
    obtain ⟨hN, hX⟩ := Nat.find_spec hEx
    rcases e : Nat.find hEx with _ | n
    · have hz : knot 0 = 0 := by decide +kernel
      have hx0 : x ≤ 0 := by
        rw [show (⟨Nat.find hEx, hN⟩ : Fin 17) = 0 from Fin.ext e] at hX
        have hxk : x ≤ (knot (0 : Fin 17) : ℝ) := hX
        simpa only [hz, Rat.cast_zero] using hxk
      have h01 : knot 0 < knot (Fin.succ (0 : Fin 16)) := (affine_right_facts 0).1
      apply onInterval 0
      · change (knot 0 : ℝ) ≤ x
        simpa only [hz, Rat.cast_zero] using hx
      · exact hx0.trans (by exact_mod_cast (hz ▸ h01).le)
    · let i : Fin 16 := ⟨n, by omega⟩
      apply onInterval i
      · exact (lt_of_not_ge fun hl ↦ Nat.find_min hEx (show n < Nat.find hEx by omega)
          ⟨by omega, hl⟩).le
      · rw [show (⟨Nat.find hEx, hN⟩ : Fin 17) = i.succ from Fin.ext e] at hX
        exact hX

private def expHalfUpper : ℚ := 606531 / 1000000

private theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ (expHalfUpper : ℝ) := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 8
  have hCheck : 1 ≤ (expHalfUpper : ℝ) * ∑ i ∈ Finset.range 8, (1 / 2 : ℝ) ^ i / i.factorial := by
    norm_num [expHalfUpper, Finset.sum_range_succ, Nat.factorial]
  exact hCheck.trans (mul_le_mul_of_nonneg_left h (by norm_num [expHalfUpper]))

private theorem exp_knot_le (i : Fin 17) :
    Real.exp (-(knot i : ℝ)) ≤ (expHalfUpper : ℝ) ^ knotTwice i := by
  rw [show -(knot i : ℝ) = (knotTwice i : ℝ) * (-(1 / 2 : ℝ)) by
    simp only [knot, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le _

private def gammaNumericalBound : ℚ :=
  2 + 3 * chordSlope 0 + ∑ i : Fin 16, slopeJump i *
    (knot i.succ ^ 2 / 2 + 2 * knot i.succ + 3) * expHalfUpper ^ knotTwice i.succ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem gammaNumericalBound_lt : gammaNumericalBound < 373 / 100 := by
  decide +kernel

/-- The normalized shape-three, unit-rate Gamma integral used in the
checkerboard signed comparison is strictly below 3.73. -/
theorem checkerboard_gammaThree_sqrt_integral_lt :
    (∫ x : ℝ, Real.sqrt (x ^ 2 + 4) ∂gammaMeasure 3 1) < 373 / 100 := by
  let μ := gammaThree
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let P (i : Fin 16) (x : ℝ) := (slopeJump i : ℝ) * max (x - (knot i.succ : ℝ)) 0
  have hiP (i : Fin 16) : Integrable (P i) μ :=
    ((checkerboard_gammaThree_positivePart (knot i.succ) (by
      simp only [knot, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; positivity)).1).const_mul _
  have hiUpper : Integrable gammaMajorant μ :=
    (Integrable.add (integrable_const 2) (gammaThree_mean.1.const_mul _)).add
      (integrable_finsetSum _ (fun i _ ↦ hiP i))
  have hBound : ∀ᵐ x ∂μ, Real.sqrt (x ^ 2 + 4) ≤ gammaMajorant x :=
    gammaThree_nonneg.mono fun _ hx ↦ radical_le_majorant hx
  have hiRadical : Integrable (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)) μ := by
    refine hiUpper.mono' (by fun_prop) ?_
    filter_upwards [hBound] with x hx
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hx
  change (∫ x : ℝ, Real.sqrt (x ^ 2 + 4) ∂μ) < _
  refine (integral_mono_ae hiRadical hiUpper hBound).trans_lt ?_
  have hP (i : Fin 16) : (∫ x, P i x ∂μ) ≤
      (slopeJump i : ℝ) * ((knot i.succ : ℝ) ^ 2 / 2 + 2 * (knot i.succ : ℝ) + 3) *
        (expHalfUpper : ℝ) ^ knotTwice i.succ := by
    have hk : (0 : ℝ) ≤ (knot i.succ : ℝ) := by
      simp only [knot, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      positivity
    have hj : (0 : ℝ) ≤ (slopeJump i : ℝ) := by exact_mod_cast slopeJump_nonneg i
    dsimp only [P]
    rw [integral_const_mul, (checkerboard_gammaThree_positivePart _ hk).2]
    calc
      _ = (slopeJump i : ℝ) * ((knot i.succ : ℝ) ^ 2 / 2 + 2 * (knot i.succ : ℝ) + 3) *
          Real.exp (-(knot i.succ : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_knot_le i.succ) (by positivity)
  have hUpper : (∫ x, gammaMajorant x ∂μ) ≤ (gammaNumericalBound : ℝ) := by
    change (∫ x, (2 + (chordSlope 0 : ℝ) * x) + ∑ i, P i x ∂μ) ≤ _
    have hC : Integrable (fun _ : ℝ ↦ (2 : ℝ)) μ := integrable_const _
    have hL : Integrable (fun x : ℝ ↦ (chordSlope 0 : ℝ) * x) μ := gammaThree_mean.1.const_mul _
    have hR : Integrable (fun x : ℝ ↦ ∑ i, P i x) μ := integrable_finsetSum _ (fun i _ ↦ hiP i)
    have hLinear : (∫ x, 2 + (chordSlope 0 : ℝ) * x ∂μ) =
        (∫ _ : ℝ, (2 : ℝ) ∂μ) + ∫ x, (chordSlope 0 : ℝ) * x ∂μ :=
      integral_add hC hL
    have hSum : (∫ x, (2 + (chordSlope 0 : ℝ) * x) + ∑ i, P i x ∂μ) =
        (∫ x, 2 + (chordSlope 0 : ℝ) * x ∂μ) + ∫ x, ∑ i, P i x ∂μ :=
      integral_add (hC.add hL) hR
    rw [hSum, hLinear,
      integral_const, probReal_univ, one_smul, integral_const_mul, gammaThree_mean.2,
      integral_finsetSum _ (fun i _ ↦ hiP i)]
    push_cast [gammaNumericalBound]
    rw [mul_comm (3 : ℝ)]
    exact add_le_add_right (Finset.sum_le_sum fun i _ ↦ hP i) _
  exact hUpper.trans_lt (by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).2 gammaNumericalBound_lt)

/-- A bounded nonnegative decreasing tilt on the positive half-line can
only lower the square-root expectation under the normalized Gamma law. -/
theorem checkerboard_gammaThree_sqrt_antitone_tilt_le {b : ℝ → ℝ} {B : ℝ}
    (hb : Measurable b) (hanti : AntitoneOn b (Ici 0))
    (hb₀ : ∀ x ∈ Ici 0, 0 ≤ b x) (hbB : ∀ x ∈ Ici 0, b x ≤ B) :
    (∫ x : ℝ, Real.sqrt (x ^ 2 + 4) * b x ∂gammaMeasure 3 1) ≤
      (373 / 100 : ℝ) * ∫ x : ℝ, b x ∂gammaMeasure 3 1 := by
  let μ := gammaThree
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let f := fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)
  let L := ∫ x, f x * b x ∂μ
  let F := ∫ x, f x ∂μ
  let A := ∫ x, b x ∂μ
  have hf₀ (x : ℝ) : 0 ≤ f x := Real.sqrt_nonneg _
  have hmono : MonotoneOn f (Ici 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    apply Real.sqrt_le_sqrt
    gcongr
  have hIntF : Integrable f μ := by
    have hdom : Integrable (fun x : ℝ ↦ x + 2) μ := gammaThree_mean.1.add (integrable_const _)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [gammaThree_nonneg] with x hx
    rw [Real.norm_of_nonneg (hf₀ x)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hIntB : Integrable b μ := by
    refine (integrable_const B).mono' hb.aestronglyMeasurable ?_
    filter_upwards [gammaThree_nonneg] with x hx
    rw [Real.norm_of_nonneg (hb₀ x hx)]
    exact hbB x hx
  have hIntFB : Integrable (fun x ↦ f x * b x) μ := by
    refine (hIntF.mul_const B).mono' ((by fun_prop : Measurable f).mul hb).aestronglyMeasurable ?_
    filter_upwards [gammaThree_nonneg] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hb₀ x hx))]
    exact mul_le_mul_of_nonneg_left (hbB x hx) (hf₀ x)
  have hPair (x y : ℝ) (hx : x ∈ Ici 0) (hy : y ∈ Ici 0) :
      f x * b x + f y * b y ≤ f x * b y + f y * b x := by
    rcases le_total x y with hxy | hyx
    · have h := mul_nonneg (sub_nonneg.mpr (hmono hx hy hxy)) (sub_nonneg.mpr (hanti hx hy hxy))
      nlinarith only [h]
    · have h := mul_nonneg (sub_nonneg.mpr (hmono hy hx hyx)) (sub_nonneg.mpr (hanti hy hx hyx))
      nlinarith only [h]
  have hInner (x : ℝ) (hx : 0 ≤ x) : f x * b x + L ≤ f x * A + F * b x := by
    have hLeft : (∫ y, f x * b x + f y * b y ∂μ) =
        (∫ _ : ℝ, f x * b x ∂μ) + ∫ y, f y * b y ∂μ :=
      integral_add (integrable_const _) hIntFB
    have hRight : (∫ y, f x * b y + f y * b x ∂μ) =
        (∫ y, f x * b y ∂μ) + ∫ y, f y * b x ∂μ :=
      integral_add (hIntB.const_mul _) (hIntF.mul_const _)
    have h := integral_mono_ae ((integrable_const (f x * b x)).add hIntFB)
      ((hIntB.const_mul (f x)).add (hIntF.mul_const (b x)))
      (gammaThree_nonneg.mono fun y hy ↦ hPair x y hx hy)
    change (∫ y, f x * b x + f y * b y ∂μ) ≤ (∫ y, f x * b y + f y * b x ∂μ) at h
    rw [hLeft, hRight, integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const] at h
    exact h
  have hLeft : (∫ x, f x * b x + L ∂μ) = (∫ x, f x * b x ∂μ) + ∫ _ : ℝ, L ∂μ :=
    integral_add hIntFB (integrable_const _)
  have hRight : (∫ x, f x * A + F * b x ∂μ) = (∫ x, f x * A ∂μ) + ∫ x, F * b x ∂μ :=
    integral_add (hIntF.mul_const _) (hIntB.const_mul _)
  have h := integral_mono_ae (hIntFB.add (integrable_const L))
    ((hIntF.mul_const A).add (hIntB.const_mul F)) (gammaThree_nonneg.mono hInner)
  change (∫ x, f x * b x + L ∂μ) ≤ (∫ x, f x * A + F * b x ∂μ) at h
  rw [hLeft, hRight, integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul] at h
  change L + L ≤ F * A + F * A at h
  have hA : 0 ≤ A := integral_nonneg_of_ae (gammaThree_nonneg.mono hb₀)
  have hF : F ≤ 373 / 100 := checkerboard_gammaThree_sqrt_integral_lt.le
  exact (show L ≤ F * A by linarith only [h]).trans (mul_le_mul_of_nonneg_right hF hA)

private theorem gammaThree_integral_eq_halfLine (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaThree) = ∫ x in Ioi 0, (x ^ 2 / 2 * Real.exp (-x)) * f x := by
  have hm : Measurable (gammaPDF 3 1) := (measurable_gammaPDFReal 3 1).ennreal_ofReal
  have hFinite : ∀ᵐ x ∂volume, gammaPDF 3 1 x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hdensity : ∀ x, (gammaPDF 3 1 x).toReal = gammaPDFReal 3 1 x := fun x ↦
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) zero_lt_one x)
  change (∫ x, f x ∂volume.withDensity (gammaPDF 3 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm hFinite]
  simp only [hdensity, smul_eq_mul]
  have hzero : ∀ x ∉ Ioi 0, gammaPDFReal 3 1 x * f x = 0 := by
    intro x hx
    have hx' : x ≤ 0 := le_of_not_gt hx
    rcases hx'.lt_or_eq with h | rfl
    · rw [gammaPDFReal, ite_eq_right (not_le.mpr h), zero_mul]
    · rw [gammaThree_pdf le_rfl]
      norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rw [gammaThree_pdf (le_of_lt hx)]

private theorem gammaThree_laplaceRay_scale (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t in Ioi 0, t ^ 2 * Real.exp (-(t * y)) * f (t * y)) =
      (2 / y ^ 3) * ∫ x, f x ∂gammaThree := by
  let g (x : ℝ) := (x ^ 2 / 2 * Real.exp (-x)) * f x
  have hEq : (∫ t in Ioi 0, t ^ 2 * Real.exp (-(t * y)) * f (t * y)) =
      ∫ t in Ioi 0, (2 / y ^ 2) * g (t * y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [g]
    field_simp [hy.ne']
  rw [hEq, integral_const_mul, integral_comp_mul_right_Ioi g 0 hy, zero_mul, smul_eq_mul,
    gammaThree_integral_eq_halfLine]
  change 2 / y ^ 2 * (y⁻¹ * ∫ x in Ioi 0, g x) = 2 / y ^ 3 * ∫ x in Ioi 0, g x
  field_simp [hy.ne']

/-- Along a Laplace ray with fixed positive Gaussian readout `y`, the
factor `t² exp (-t*y)` becomes the Gamma density after setting `x=t*y`.
A bounded decreasing nonnegative factor preserves the `373/100` bound. -/
theorem checkerboard_laplaceRay_sqrt_antitone_tilt_le {y : ℝ} (hy : 0 < y)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hanti : AntitoneOn b (Ici 0))
    (hb₀ : ∀ x ∈ Ici 0, 0 ≤ b x) (hbB : ∀ x ∈ Ici 0, b x ≤ B) :
    (∫ t in Ioi 0, t ^ 2 * Real.exp (-(t * y)) * (Real.sqrt ((t * y) ^ 2 + 4) * b t)) ≤
      (373 / 100 : ℝ) * ∫ t in Ioi 0, t ^ 2 * Real.exp (-(t * y)) * b t := by
  let c (x : ℝ) := b (x / y)
  have hc : Measurable c := hb.comp (measurable_id.div_const _)
  have hy' (x : ℝ) (hx : x ∈ Ici 0) : x / y ∈ Ici 0 := div_nonneg hx hy.le
  have hcAnti : AntitoneOn c (Ici 0) := by
    intro x hx z hz hxz
    exact hanti (hy' x hx) (hy' z hz) (div_le_div_of_nonneg_right hxz hy.le)
  have hct (t : ℝ) : c (t * y) = b t := by
    dsimp only [c]
    rw [mul_div_cancel_right₀ _ hy.ne']
  simp_rw [← hct]
  rw [gammaThree_laplaceRay_scale (fun x ↦ Real.sqrt (x ^ 2 + 4) * c x) hy,
    gammaThree_laplaceRay_scale c hy]
  have h := checkerboard_gammaThree_sqrt_antitone_tilt_le hc hcAnti
    (fun x hx ↦ hb₀ _ (hy' x hx)) (fun x hx ↦ hbB _ (hy' x hx))
  calc
    _ ≤ (2 / y ^ 3) * ((373 / 100 : ℝ) * ∫ x, c x ∂gammaThree) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem sqrt_add_four_eq_norm_pair (x : ℝ) :
    Real.sqrt (x ^ 2 + 4) = ‖WithLp.toLp 2 (x, (2 : ℝ))‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (x ^ 2 + 4) = Real.sqrt (‖x‖ ^ 2 + ‖(2 : ℝ)‖ ^ 2)
  norm_num [Real.norm_eq_abs, sq_abs]

private theorem convexOn_sqrt_add_four : ConvexOn ℝ univ (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hVec : WithLp.toLp 2 (a * x + b * y, (2 : ℝ)) =
      a • WithLp.toLp 2 (x, (2 : ℝ)) + b • WithLp.toLp 2 (y, (2 : ℝ)) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    apply congrArg (WithLp.toLp 2)
    refine Prod.ext rfl ?_
    change 2 = a * 2 + b * 2
    linarith
  change Real.sqrt ((a * x + b * y) ^ 2 + 4) ≤ a * Real.sqrt (x ^ 2 + 4) + b * Real.sqrt (y ^ 2 + 4)
  simp only [sqrt_add_four_eq_norm_pair, hVec]
  calc
    _ ≤ ‖a • WithLp.toLp 2 (x, (2 : ℝ))‖ + ‖b • WithLp.toLp 2 (y, (2 : ℝ))‖ := norm_add_le _ _
    _ = _ := by simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Conditional Jensen for the radical used in the signed comparison.
The application takes the conditional mean of `t * Y` given the ray parameter `t`. -/
theorem checkerboard_sqrt_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {X : Ω → ℝ} (hX : Integrable X μ) :
    (fun ω ↦ Real.sqrt ((μ[X | m] ω) ^ 2 + 4)) ≤ᵐ[μ]
      μ[(fun ω ↦ Real.sqrt ((X ω) ^ 2 + 4)) | m] := by
  let f := fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)
  have hf : Continuous f := by fun_prop
  have hdom : Integrable (fun ω ↦ ‖X ω‖ + 2) μ := hX.norm.add (integrable_const 2)
  have hInt : Integrable (f ∘ X) μ := by
    refine hdom.mono' (hf.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω ↦ by
      dsimp only [Function.comp_apply, f]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_abs (X ω), abs_nonneg (X ω)]⟩
  exact convexOn_sqrt_add_four.map_condExp_le_univ hm hf.lowerSemicontinuous hX hInt

end

end PEPSProofs.ReadoutBorn

import PEPSProofs.CheckerboardSixDimerExchange

/-! The three Cauchy–Schwarz terms of the degree-twelve shifted
remainder in ext:thm:checkerboardsixthree. We keep the joint law of
each angular variable for both its positive and its inverse moments. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal Kronecker MatrixOrder ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

private def giftShift {Ω : Type*} {K : ℕ} (b : ℕ) (c : ℚ) (B : Ω → Matrix (Fin K) (Fin K) ℂ)
    (z : Ω × Sample (Fin b × Fin 6) × Sample (Fin 6 × (Fin 6 × Fin K))) : ℝ :=
  recipientAngle (normalizedGaussianWishart z.2.1 ⊗ₖ B z.1) z.2.2 / (c : ℝ)

private theorem measurable_giftShift {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (b : ℕ) (c : ℚ)
    (B : Ω → Matrix (Fin K) (Fin K) ℂ) (hB : ∀ i j, Measurable (fun y ↦ B y i j)) :
    Measurable (giftShift b c B) := by
  let A (z : Ω × Sample (Fin b × Fin 6)) := normalizedGaussianWishart z.2 ⊗ₖ B z.1
  have hA (i j : Fin 6 × Fin K) : Measurable (fun y ↦ A y i j) :=
    ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_snd).mul
      ((hB i.2 j.2).comp measurable_fst)
  have h := (measurable_probeTrace_joint (a := 6) (A := A) hA).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact ((h.div ((measurable_gaussianProbeTrace 1).comp measurable_snd.snd)).const_mul _).div_const _

private def giftShiftLaw {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (ν : Measure Ω)
    (b : ℕ) (c : ℚ) (B : Ω → Matrix (Fin K) (Fin K) ℂ) : Measure ℝ :=
  (ν.prod ((law (Fin b × Fin 6)).prod (law (Fin 6 × (Fin 6 × Fin K))))).map (giftShift b c B)

private theorem giftShiftLaw_integral {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (ν : Measure Ω)
    (b : ℕ) (c : ℚ) (B : Ω → Matrix (Fin K) (Fin K) ℂ) (hB : ∀ i j, Measurable (fun y ↦ B y i j))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂giftShiftLaw ν b c B) =
      ∫⁻ y, ∫⁻ w, ∫⁻ x, f (giftShift b c B (y,w,x))
        ∂law (Fin 6 × (Fin 6 × Fin K)) ∂law (Fin b × Fin 6) ∂ν := by
  have hm := measurable_giftShift b c B hB
  rw [giftShiftLaw, lintegral_map hf hm, lintegral_prod (fun z ↦ f (giftShift b c B z)) (hf.comp hm).aemeasurable]
  refine lintegral_congr (fun y ↦ ?_)
  exact lintegral_prod _ ((hf.comp hm).comp measurable_prodMk_left).aemeasurable

/-- Law of the angular variable divided by the positive Taylor center.
All donations use independent draws, including both draws in the last case. -/
def sixDimerShiftLaw (b : ℕ) (c : ℚ) (gifts : Fin 3) : Measure ℝ :=
  match gifts with
  | 0 => ((law (Fin b × Fin 6)).prod (law (Fin 6 × Fin 6))).map
      (fun z ↦ gaussianWishartAngular z.2 z.1 / (c : ℝ))
  | 1 => giftShiftLaw (law (Fin 6 × Fin 2)) b c normalizedGaussianWishart
  | _ => giftShiftLaw ((law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) b c sixDimerGiftPair

private theorem measurable_sixDimerZero (b : ℕ) (c : ℚ) :
    Measurable (fun z : Sample (Fin b × Fin 6) × Sample (Fin 6 × Fin 6) ↦
      gaussianWishartAngular z.2 z.1 / (c : ℝ)) := by
  exact (measurable_gaussianWishartAngular.comp measurable_swap).div_const _

private theorem measurable_sixDimerGiftPair (i j : Fin 4) :
    Measurable (fun y ↦ sixDimerGiftPair y i j) := by
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
  exact ((measurable_dimerNormalized_entry (e i).1 (e j).1).comp measurable_fst).mul
    ((measurable_dimerNormalized_entry (e i).2 (e j).2).comp measurable_snd)

theorem sixDimerShiftLaw_inverse (b m : ℕ) (c : ℚ) (gifts : Fin 3) :
    (∫⁻ t, ENNReal.ofReal ((t ^ m)⁻¹) ∂sixDimerShiftLaw b c gifts) =
      sixDimerShiftedMoment b m c gifts := by
  have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((t ^ m)⁻¹)) :=
    (measurable_id.pow_const m).inv.ennreal_ofReal
  fin_cases gifts
  · have hm := measurable_sixDimerZero b c
    simp only [Fin.zero_eta, sixDimerShiftLaw, sixDimerShiftedMoment]
    rw [lintegral_map hf hm]
    exact lintegral_prod _ (hf.comp hm).aemeasurable
  · exact giftShiftLaw_integral (law (Fin 6 × Fin 2)) b c normalizedGaussianWishart
      measurable_dimerNormalized_entry _ hf
  · exact giftShiftLaw_integral ((law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) b c
      sixDimerGiftPair measurable_sixDimerGiftPair _ hf

/-- Cauchy–Schwarz for one of the three terms in the shifted Taylor
remainder. No independence between the two powers of t is assumed. -/
theorem shifted_twelve_tail_le (μ : Measure ℝ) (k : ℕ) :
    (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 12 * |(t ^ k)⁻¹|) ∂μ) ≤
      (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 24) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ t, ENNReal.ofReal ((t ^ (2 * k))⁻¹) ∂μ) ^ (1 / 2 : ℝ) := by
  let f (t : ℝ) := ENNReal.ofReal ((1 - t) ^ 12)
  let g (t : ℝ) := ENNReal.ofReal |(t ^ k)⁻¹|
  have hf : Measurable f := ((measurable_const.sub measurable_id).pow_const 12).ennreal_ofReal
  have hg : Measurable g := (continuous_abs.measurable.comp (measurable_id.pow_const k).inv).ennreal_ofReal
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have h₁ (t : ℝ) : f t ^ (2 : ℝ) = ENNReal.ofReal ((1 - t) ^ 24) := by
    rw [ENNReal.rpow_two, show 24 = 12 * 2 by decide, pow_mul, ENNReal.ofReal_pow (by positivity)]
  have h₂ (t : ℝ) : g t ^ (2 : ℝ) = ENNReal.ofReal ((t ^ (2 * k))⁻¹) := by
    rw [ENNReal.rpow_two, Nat.mul_comm, pow_mul, ← inv_pow, ← sq_abs ((t ^ k)⁻¹),
      ENNReal.ofReal_pow (abs_nonneg _)]
  simp_rw [h₁, h₂] at h
  refine le_trans (le_of_eq ?_) h
  exact lintegral_congr fun t ↦ ENNReal.ofReal_mul (by positivity)

/-- The 54 mixed terms use the very same laws as the inverse-moment table. -/
theorem sixDimer_tail_term (p : Fin 2) (j g r : Fin 3) (c : ℚ) (hc : 0 < c) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let k := 3 - r.val
    let μ := sixDimerShiftLaw b c g
    (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 12 * |(t ^ k)⁻¹|) ∂μ) ≤
      (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 24) ∂μ) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (sixDimerRemainderQ b (2 ^ g.val) (2 * k) c : ℝ) ^ (1 / 2 : ℝ) := by
  intro b k μ
  refine (shifted_twelve_tail_le μ k).trans (mul_le_mul' le_rfl ?_)
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [show μ = sixDimerShiftLaw b c g from rfl, sixDimerShiftLaw_inverse]
  exact sixDimer_shifted_table p j g r c hc

/-- The degree-twelve correction uses binomial coefficients 1, 12, 78.
The factor from the twenty-fourth moment is common to all three terms. -/
def sixDimerTail (t : ℝ) : ℝ≥0∞ :=
  ∑ r : Fin 3, (Nat.choose (11 + r.val) r.val : ℝ≥0∞) *
    ENNReal.ofReal ((1 - t) ^ 12 * |(t ^ (3 - r.val))⁻¹|)

theorem sixDimer_tail_le (p : Fin 2) (j g : Fin 3) (c : ℚ) (hc : 0 < c) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let μ := sixDimerShiftLaw b c g
    (∫⁻ t, sixDimerTail t ∂μ) ≤
      (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 24) ∂μ) ^ (1 / 2 : ℝ) *
      ∑ r : Fin 3, (Nat.choose (11 + r.val) r.val : ℝ≥0∞) *
        ENNReal.ofReal (sixDimerRemainderQ b (2 ^ g.val) (2 * (3 - r.val)) c : ℝ) ^ (1 / 2 : ℝ) := by
  intro b μ
  unfold sixDimerTail
  rw [lintegral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), mul_left_comm _ (Nat.choose _ _ : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (sixDimer_tail_term p j g r c hc)
  · intro r _
    exact measurable_const.mul (((measurable_const.sub measurable_id).pow_const 12).mul
      (continuous_abs.measurable.comp (measurable_id.pow_const (3 - r.val)).inv)).ennreal_ofReal

open scoped Matrix.Norms.L2Operator in
private theorem sixDimer_recipient_support {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (a : ℕ) (ha : 0 < a) (hI : Fintype.card I ≤ 24)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1) (c : ℚ) (hc : 1 ≤ c) :
    ∀ᵐ x ∂law (Fin a × I), recipientAngle τ x / (c : ℝ) ∈ Set.Ioc (0 : ℝ) 24 := by
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos ha τ hτ ht,
    gaussianProbeMatrix_trace_re_ae_pos (I := I) ha] with x hx hx'
  have hNorm : ‖τ‖ ≤ 1 := hτ.l2_opNorm_le_trace_re.trans (by simp [ht])
  have hTrace := (gaussianProbeMatrix_posSemidef x).norm_trace_mul_le τ
  rw [Matrix.trace_mul_comm] at hTrace
  have hNum : gaussianProbeTrace τ x ≤ (gaussianProbeMatrix x).trace.re :=
    (Complex.re_le_norm _).trans (hTrace.trans (mul_le_of_le_one_right hx'.le hNorm))
  have hD : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold recipientAngle gaussianWishartNormalizedProbe
  rw [show gaussianProbeTrace 1 x = (gaussianProbeMatrix x).trace.re by simp [gaussianProbeTrace]]
  have hPos := mul_pos hD (div_pos hx hx')
  refine ⟨div_pos hPos (zero_lt_one.trans_le hc'), (div_le_self hPos.le hc').trans ?_⟩
  exact (mul_le_of_le_one_right hD.le ((div_le_one₀ hx').mpr hNum)).trans (by exact_mod_cast hI)

private theorem giftShiftLaw_support {Ω : Type*} [MeasurableSpace Ω] {K b : ℕ} [NeZero K]
    (ν : Measure Ω) (hK : K ≤ 4) (hb : 0 < b) (c : ℚ) (hc : 1 ≤ c)
    (B : Ω → Matrix (Fin K) (Fin K) ℂ) (hB : ∀ i j, Measurable (fun y ↦ B y i j))
    (hρ : ∀ᵐ y ∂ν, (B y).PosSemidef ∧ (B y).trace = 1) :
    ∀ᵐ t ∂giftShiftLaw ν b c B, t ∈ Set.Ioc (0 : ℝ) 24 := by
  have hm := measurable_giftShift b c B hB
  refine (ae_map_iff hm.aemeasurable ?_).mpr ?_
  · exact measurableSet_Ioc
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact hm measurableSet_Ioc
  filter_upwards [hρ] with y hy
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (hm.comp (measurable_const.prodMk measurable_id)) measurableSet_Ioc
  filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) hb] with w hw
  refine sixDimer_recipient_support 6 (by decide) ?_
    (normalizedGaussianWishart w ⊗ₖ B y) ((normalizedGaussianWishart_posSemidef w).kronecker hy.1) ?_ c hc
  · simp only [Fintype.card_prod, Fintype.card_fin]; omega
  · rw [trace_kronecker, normalizedGaussianWishart_trace w hw, hy.2, one_mul]

/-- Six base directions and at most two binary donations give a
uniform bound of 24 on the angle after division by any center ≥ 1. -/
theorem sixDimerShiftLaw_support {b : ℕ} (hb : 0 < b) (c : ℚ) (hc : 1 ≤ c) (g : Fin 3) :
    ∀ᵐ t ∂sixDimerShiftLaw b c g, t ∈ Set.Ioc (0 : ℝ) 24 := by
  fin_cases g
  · have hm := measurable_sixDimerZero b c
    refine (ae_map_iff hm.aemeasurable ?_).mpr ?_
    · exact measurableSet_Ioc
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact hm measurableSet_Ioc
    refine (Measure.ae_ae_comm ?_).mpr ?_
    · exact hm measurableSet_Ioc
    filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) (by decide : 0 < 6)] with z hz
    exact sixDimer_recipient_support b hb (by simp) _ (normalizedGaussianWishart_posSemidef z)
      (normalizedGaussianWishart_trace z hz) c hc
  · refine giftShiftLaw_support (law (Fin 6 × Fin 2)) (by decide : 2 ≤ 4) hb c hc
      normalizedGaussianWishart measurable_dimerNormalized_entry ?_
    filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 6)] with y hy
    exact ⟨normalizedGaussianWishart_posSemidef y, normalizedGaussianWishart_trace y hy⟩
  · exact giftShiftLaw_support ((law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) le_rfl hb c hc
      sixDimerGiftPair measurable_sixDimerGiftPair sixDimerGiftPair_density

instance sixDimerShiftLaw_probability (b : ℕ) (c : ℚ) (g : Fin 3) :
    IsProbabilityMeasure (sixDimerShiftLaw b c g) := by
  fin_cases g
  · have hm := measurable_sixDimerZero b c
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · have hm := measurable_giftShift b c (normalizedGaussianWishart (p := 6) (I := Fin 2))
      measurable_dimerNormalized_entry
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · have hm := measurable_giftShift b c sixDimerGiftPair measurable_sixDimerGiftPair
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem sixDimerShiftLaw_integrable {b : ℕ} (hb : 0 < b) (c : ℚ) (hc : 1 ≤ c) (g : Fin 3)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (sixDimerShiftLaw b c g) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 24) hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [sixDimerShiftLaw_support hb c hc g] with t ht
  exact hC t ⟨ht.1.le, ht.2⟩

private theorem giftShiftLaw_map {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (ν : Measure Ω)
    (b : ℕ) (c : ℚ) (B : Ω → Matrix (Fin K) (Fin K) ℂ) (hB : ∀ i j, Measurable (fun y ↦ B y i j)) :
    (giftShiftLaw ν b 1 B).map (fun t ↦ t / (c : ℝ)) = giftShiftLaw ν b c B := by
  have hd : Measurable (fun t : ℝ ↦ t / (c : ℝ)) := measurable_id.div_const _
  unfold giftShiftLaw
  rw [Measure.map_map hd (measurable_giftShift b 1 B hB)]
  simp only [Function.comp_def, giftShift, Rat.cast_one, div_one]
  rfl

/-- Changing the Taylor center is exactly a pushforward by division.
In particular, the measure at center one is the unscaled angular law. -/
theorem sixDimerShiftLaw_map (b : ℕ) (c : ℚ) (g : Fin 3) :
    (sixDimerShiftLaw b 1 g).map (fun t ↦ t / (c : ℝ)) = sixDimerShiftLaw b c g := by
  have hd : Measurable (fun t : ℝ ↦ t / (c : ℝ)) := measurable_id.div_const _
  fin_cases g
  · have hm := measurable_sixDimerZero b 1
    simp only [Fin.zero_eta, sixDimerShiftLaw]
    rw [Measure.map_map hd hm]
    simp only [Function.comp_def, Rat.cast_one, div_one]
  · exact giftShiftLaw_map (law (Fin 6 × Fin 2)) b c normalizedGaussianWishart
      measurable_dimerNormalized_entry
  · exact giftShiftLaw_map ((law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) b c
      sixDimerGiftPair measurable_sixDimerGiftPair

/-- Integrate a measurable function of the original two-gift angle
in the order donor pair, white endpoint, recipient. -/
theorem sixDimer_two_integral (b : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂sixDimerShiftLaw b 1 2) =
      ∫⁻ y, ∫⁻ w, ∫⁻ x, f (recipientAngle (normalizedGaussianWishart w ⊗ₖ sixDimerGiftPair y) x)
        ∂law (Fin 6 × (Fin 6 × Fin 4)) ∂law (Fin b × Fin 6)
        ∂(law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2)) := by
  have h := giftShiftLaw_integral ((law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) b 1
    sixDimerGiftPair measurable_sixDimerGiftPair f hf
  simp only [giftShift, Rat.cast_one, div_one] at h
  exact h

end PEPSProofs.ReadoutBorn

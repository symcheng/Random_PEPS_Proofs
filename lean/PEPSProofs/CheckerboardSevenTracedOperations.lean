import PEPSProofs.CheckerboardSevenTracedTable
import PEPSProofs.CheckerboardSevenTracedSingleton

/-! The fully traced native Gaussian moment for each of the 27 operations.
The independent donor law is explicit. Its use at a routed cut is a separate step. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

open CheckerboardSeven (tracedTarget operationCharge operation_price)
open SevenDimerCertificate (dimerBlock)

def singleMoment (a : ℕ) : ℕ → ℝ≥0∞
  | 0 => ∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-(8 / 3 : ℝ))) ∂law (Fin a)
  | 1 => ∫⁻ z, ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1) z.2 ^ (-(8 / 3 : ℝ)))
      ∂(law (Fin 2 × Fin 7)).prod (law (Fin a × Fin 7))
  | 2 => ∫⁻ z, ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1.1 ⊗ₖ donorDensity z.1.2)
      z.2 ^ (-(8 / 3 : ℝ))) ∂((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7))).prod
        (law (Fin a × (Fin 7 × Fin 7)))
  | _ => ∞

theorem drop_one {a : ℕ} (ha : 3 ≤ a) : singleMoment a 1 ≤ singleMoment a 0 := by
  let f (x : ℝ) := ENNReal.ofReal (x ^ (-(8 / 3 : ℝ)))
  have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
  have hq : 0 < (a : ℝ) + -(8 / 3 : ℝ) := by
    have h : (3 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hm : Measurable (fun z : Gift × Sample (Fin a × Fin 2) ↦ f (gaussianProbeTrace (single z.1) z.2)) :=
    hf.comp (measurable_probeTrace_joint (A := single) measurable_dimerNormalized_entry)
  change (∫⁻ z, f (gaussianProbeTrace (donorDensity z.1) z.2)
    ∂(law (Fin 2 × Fin 7)).prod (law (Fin a × Fin 7))) ≤ _
  rw [native_singleGift_lintegral (by decide : 2 ≤ 7) a f hf, lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Gift, singleMoment a 0 ∂giftLaw := by
      apply lintegral_mono_ae
      filter_upwards [gift_trace] with y hy
      rw [singleMoment, gaussianColumnMean_rpow_lintegral_eq_gamma (by omega) hq]
      exact gaussianProbeTrace_rpow_lintegral_le_gamma (by omega) (single y)
        (normalizedGaussianWishart_posSemidef y) hy (Or.inl (by norm_num)) hq
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem single_zero (i : Fin 3) :
    singleMoment (2 * 7 ^ (i.val + 2)) 0 ≤ ENNReal.ofReal (tracedTarget (.inr (.inl i)) 0 : ℝ) := by
  exact checkerboardSeven_gaussianSingleton_noGifts_endpoint (.inr (.inl i)) rfl

theorem black_single (i : Fin 3) {h : ℕ}
    (hh : h ≤ CheckerboardSevenBlock.capacity (.inl i)) :
    singleMoment (2 * 7 ^ (i.val + 2)) h ≤ ENNReal.ofReal (tracedTarget (.inl i) h : ℝ) := by
  change h ≤ 1 * (4 - (i.val + 2) - 0) at hh
  have h₂ : h ≤ 2 := by omega
  interval_cases h
  · exact single_zero i
  · have ha : 3 ≤ 2 * 7 ^ (i.val + 2) := by fin_cases i <;> decide
    exact (drop_one ha).trans (single_zero i)
  · have hi : i = 0 := by omega
    subst i
    change singleMoment 98 2 ≤ ENNReal.ofReal ((101830 / 100000 : ℚ) : ℝ)
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact native_traced_twoGift_endpoint

def dimerMoment (a b : ℕ) : ℕ → ℝ≥0∞
  | 0 => readoutDimerDimensionMoment a b 7 (8 / 3)
  | 1 => ∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ)))
      ∂singleGiftDimerNativeLawWithRows a b
  | 2 => ∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂twoDonorDimerNativeLaw a b
  | _ => ∞

def nativeTrace (b : CheckerboardSevenBlock) (h : ℕ) : ℝ≥0∞ :=
  let a := 2 * 7 ^ b.firstEarlier
  if b.internalEdge = 0 then singleMoment a h else dimerMoment a b.columns h

theorem native_bound (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    nativeTrace b h ≤ ENNReal.ofReal (tracedTarget b h : ℝ) := by
  rcases b with i | i | ⟨i,j⟩
  · exact black_single i hh
  · simp only [CheckerboardSevenBlock.capacity, CheckerboardSevenBlock.blackCount, zero_mul] at hh
    have : h = 0 := by omega
    subst h
    exact single_zero i
  · change h ≤ 1 * (4 - (i.val + 1) - 1) at hh
    have h₂ : h ≤ 2 := by omega
    obtain ⟨h0, h1, h2⟩ := traced_table i j
    have he : 2 * (dimerBlock i j).rows = 2 * 7 ^ (i.val + 1) := by
      change 2 * (1 * 7 ^ (i.val + 1)) = _
      rw [one_mul]
    rw [he] at h0 h1 h2
    interval_cases h
    · exact h0
    · exact h1
    · exact h2

/-- Pair the actual traced moment with any mixed moment satisfying the mixed
certificate for the same operation and the same number of gifts. -/
theorem paired_native (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity)
    {u : ℝ≥0∞} (hu : u ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ)) :
    u ^ (3 / 8 : ℝ) * nativeTrace b h ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (operationCharge b h : ℝ)) := by
  have hq : (0 : ℝ) ≤ 3 / 8 := by norm_num
  exact (mul_le_mul' (ENNReal.rpow_le_rpow hu hq)
    (ENNReal.rpow_le_rpow (native_bound b hh) hq)).trans (operation_price b hh)

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

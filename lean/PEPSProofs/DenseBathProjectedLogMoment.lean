import PEPSProofs.BornTiltActualStep
import PEPSProofs.BornTiltGraphLog

/-! Higher logarithmic moments for dense-bath holes with arbitrary sharp
history profiles. The negative half moment also covers a single projected row. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private abbrev denseBathProfileGammaMoment (p : ℕ) (s : ℝ) : ℝ≥0∞ :=
  max (bornGammaMeanMoment p s) (bornGammaMeanMoment 1 s)

/-- Uniform insertion log-moment bound allowing both an ordinary and a
projected site in either Born profile. -/
def denseBathProjectedTiltLogMomentBound (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  let term (m : ℝ≥0∞) := m ^ (1 / 6 : ℝ) * denseBathProfileGammaMoment p 6 ^ (1 / 6 : ℝ) *
    bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ)
  ENNReal.ofReal ((12 * t) ^ t) * (term (1 + denseBathProfileGammaMoment p 1) +
    term (denseBathProfileGammaMoment p (-(1 / 2))))

theorem denseBathProjectedTiltLogMomentBound_ne_top (p : ℕ) (t : ℝ) :
    denseBathProjectedTiltLogMomentBound p t ≠ ∞ := by
  have hm (s : ℝ) : denseBathProfileGammaMoment p s ≠ ∞ :=
    ne_of_lt (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hTerm (m : ℝ≥0∞) (hm' : m ≠ ∞) :
      m ^ (1 / 6 : ℝ) * denseBathProfileGammaMoment p 6 ^ (1 / 6 : ℝ) *
        bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm')
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hm 6)))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨hTerm _ (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hm 1⟩), hTerm _ (hm _)⟩)

set_option maxHeartbeats 600000 in
/-- The uniform fresh-site log moment holds with either physical profile in
the target and in the Born numerator. The baseline traces all rows. -/
theorem denseBath_closedSite_bornTilt_abs_log_lintegral {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 1 < p) {t : ℝ} (ht : 0 < t)
    (τ τ₀ τb : Matrix I I ℂ) (hτ : τ.PosSemidef) (htτ : τ.trace = 1)
    (hτ₀ : τ₀.PosSemidef) (htτ₀ : τ₀.trace = 1) (hτb : τb.PosSemidef) (htτb : τb.trace = 1)
    (φ φ₀ : Option (Fin p → ℂ))
    (hφ : ∀ ψ, φ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    (hφ₀ : ∀ ψ, φ₀ = some ψ → ∑ j, Complex.normSq (ψ j) = 1) :
    (∫⁻ x, ENNReal.ofReal (|Real.log (bornClosedSiteProbe τ φ x)| ^ t *
      (bornClosedSiteProbe τ₀ φ₀ x / bornClosedSiteProbe τb none x))
      ∂law (Fin p × (Fin 1 × I))) ≤ denseBathProjectedTiltLogMomentBound p t := by
  let _ : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  let μ := law (Fin p × (Fin 1 × I))
  let X := bornClosedSiteProbe (d := 1) τ φ
  let Y := bornClosedSiteProbe (d := 1) τ₀ φ₀
  let Z := bornClosedSiteProbe (d := 1) (p := p) τb none
  have hn : ∀ ψ : Fin p → ℂ, (none : Option (Fin p → ℂ)) = some ψ →
      ∑ j, Complex.normSq (ψ j) = 1 := by simp
  have hX : Measurable X := bornClosedSiteProbe_measurable τ φ hφ
  have hY : Measurable Y := bornClosedSiteProbe_measurable τ₀ φ₀ hφ₀
  have hZ : Measurable Z := bornClosedSiteProbe_measurable τb none hn
  have hXN : ∀ᵐ x ∂μ, 0 ≤ X x := (bornClosedSiteProbe_ae_pos zero_lt_one τ hτ htτ φ hφ).mono fun _ h ↦ h.le
  have hYN : ∀ᵐ x ∂μ, 0 ≤ Y x := (bornClosedSiteProbe_ae_pos zero_lt_one τ₀ hτ₀ htτ₀ φ₀ hφ₀).mono fun _ h ↦ h.le
  have hZN : ∀ᵐ x ∂μ, 0 ≤ Z x := (bornClosedSiteProbe_ae_pos zero_lt_one τb hτb htτb none hn).mono fun _ h ↦ h.le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hShape (profile : Option (Fin p → ℂ)) : 1 ≤ (bornClosedSiteShape 1 profile : ℝ) := by
    cases profile <;> simp [bornClosedSiteShape]; linarith
  have hMoment (T : Matrix I I ℂ) (hT : T.PosSemidef) (htrace : T.trace = 1)
      (profile : Option (Fin p → ℂ)) (hprof : ∀ ψ, profile = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
      (s : ℝ) (hs : s ≤ 0 ∨ 1 ≤ s) (hs' : -(1 / 2) ≤ s) :
      (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe T profile x ^ s) ∂μ) ≤ denseBathProfileGammaMoment p s := by
    refine (bornClosedSiteProbe_rpow_lintegral_le_gamma zero_lt_one T hT htrace profile hprof hs
      (by linarith [hShape profile])).trans ?_
    cases profile with
    | none => simpa only [bornClosedSiteShape, mul_one] using le_max_left _ _
    | some ψ => exact le_max_right _ _
  have hHalf : (∫⁻ x, ENNReal.ofReal (X x ^ (1 / 2 : ℝ)) ∂μ) ≤
      1 + denseBathProfileGammaMoment p 1 := by
    calc
      _ ≤ ∫⁻ x, 1 + ENNReal.ofReal (X x ^ (1 : ℝ)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hXN] with x hx
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hx _)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow, Real.rpow_one]
        nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (X x) - 1)]
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (hMoment τ hτ htτ φ hφ 1 (Or.inr le_rfl) (by norm_num))
  have hNegHalf : (∫⁻ x, ENNReal.ofReal (X x ^ (-(1 / 2) : ℝ)) ∂μ) ≤
      denseBathProfileGammaMoment p (-(1 / 2)) :=
    hMoment τ hτ htτ φ hφ _ (Or.inl (by norm_num)) le_rfl
  have hSix : (∫⁻ x, ENNReal.ofReal (Y x ^ (1 * 6 : ℝ)) ∂μ) ≤ denseBathProfileGammaMoment p 6 := by
    simpa only [one_mul] using hMoment τ₀ hτ₀ htτ₀ φ₀ hφ₀ 6 (Or.inr (by norm_num)) (by norm_num)
  have hDen : (∫⁻ x, ENNReal.ofReal (Z x ^ (-(1 * (3 / 2 : ℝ)))) ∂μ) ≤
      bornGammaMeanMoment p (-(3 / 2)) := by
    simpa only [one_mul, bornClosedSiteShape, mul_one] using
      bornClosedSiteProbe_rpow_lintegral_le_gamma zero_lt_one τb hτb htτb none hn
        (s := -(3 / 2)) (Or.inl (by norm_num)) (by simp [bornClosedSiteShape]; linarith)
  let term (m : ℝ≥0∞) := m ^ (1 / 6 : ℝ) * denseBathProfileGammaMoment p 6 ^ (1 / 6 : ℝ) *
    bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ)
  have hPow (s : ℝ) {m : ℝ≥0∞} (hms : (∫⁻ x, ENNReal.ofReal (X x ^ (s * 6)) ∂μ) ≤ m) :
      (∫⁻ x, ENNReal.ofReal (X x ^ s * (Y x / Z x)) ∂μ) ≤ term m := by
    have hA : (∫⁻ x, ENNReal.ofReal (X x ^ (-(-s * 6))) ∂μ) ≤ m := by
      simpa only [neg_mul, neg_neg] using hms
    simpa only [term, neg_neg, Real.rpow_one, show (6 : ℝ)⁻¹ = 1 / 6 by norm_num,
      show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using
      bornTilt_threeFactor_lintegral_le μ X Y Z hX hY hZ hXN hYN hZN (-s) 1
        (a := 6) (b := 6) (g := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hSix hDen
  have hMeas (s : ℝ) : Measurable (fun x ↦ X x ^ s * (Y x / Z x)) := by fun_prop
  have hNN (s : ℝ) : ∀ᵐ x ∂μ, 0 ≤ X x ^ s * (Y x / Z x) := by
    filter_upwards [hXN, hYN, hZN] with x hx hy hz
    exact mul_nonneg (Real.rpow_nonneg hx _) (div_nonneg hy hz)
  have hLe : ∀ᵐ x ∂μ, |Real.log (X x)| ^ t * (Y x / Z x) ≤
      (12 * t) ^ t * (X x ^ (1 / 12 : ℝ) * (Y x / Z x) + X x ^ (-(1 / 12 : ℝ)) * (Y x / Z x)) := by
    filter_upwards [hXN, hYN, hZN] with x hx hy hz
    have h := mul_le_mul_of_nonneg_right (abs_log_rpow_le_scaled_rpow hx ht (by norm_num : 0 < (1 / 12 : ℝ)))
      (div_nonneg hy hz)
    rw [show t / (1 / 12 : ℝ) = 12 * t by ring, mul_assoc, add_mul] at h
    exact h
  refine (lintegral_ofReal_le_scaled_sum μ _ _ _ (by positivity)
    (hMeas _) (hMeas _) (hNN _) (hNN _) hLe).trans ?_
  have hPos := hPow (1 / 12) (by simpa only [show (1 / 12 : ℝ) * 6 = 1 / 2 by norm_num] using hHalf)
  have hNeg := hPow (-(1 / 12)) (by
    simpa only [show (-(1 / 12) : ℝ) * 6 = -(1 / 2) by norm_num] using hNegHalf)
  exact mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) zero_le

section Graph

open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

set_option maxHeartbeats 700000 in
/-- The insertion logarithm has the same uniform moment bound with either a
projected or an ordinary hole in either history profile. -/
theorem denseBath_bornDefectInsertion_bornTilt_abs_log_lintegral (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V)
    (v : V) (hv : v ∉ U) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v z)| ^ t)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤ denseBathProjectedTiltLogMomentBound p t := by
  classical
  let _ : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  apply bornDefectInsertion_bornTilt_abs_log_lintegral_of_fresh hD hp H K y a U v t
  let U₀ := (Finset.univ : Finset V).erase v
  let S : Finset (IncidentEdge G v) := ∅
  let e := bornClosedSampleEquiv (D := D) (p := p) v S
  have hv₀ : v ∉ U₀ := Finset.notMem_erase _ _
  have hClosed (B : Finset V) : BornCommonClosed v B S := by simp [BornCommonClosed, S]
  filter_upwards [bornDefectInsertion_closedProbe_ae hD K a U v hv S (hClosed U),
    bornDefectInsertion_closedProbe_ae hD H y U₀ v hv₀ S (hClosed U₀),
    bornBaselineInsertion_closedProbe_ae hD (p := p) U₀ v hv₀ S (hClosed U₀)] with r hτ hτ₀ hτb
  obtain ⟨τ, hτ, htτ, hRead⟩ := hτ
  obtain ⟨τ₀, hτ₀, htτ₀, hRead₀⟩ := hτ₀
  obtain ⟨τb, hτb, htτb, hReadb⟩ := hτb
  let φ := bornSiteProfile K a v
  let φ₀ := bornSiteProfile H y v
  let f (x : Sample (Fin p × (Fin 1 × OpenConfig S D))) :=
    ENNReal.ofReal (|Real.log (bornClosedSiteProbe τ φ x)| ^ t *
      (bornClosedSiteProbe τ₀ φ₀ x / bornClosedSiteProbe τb none x))
  have hn : ∀ ψ : Fin p → ℂ, (none : Option (Fin p → ℂ)) = some ψ →
      ∑ j, Complex.normSq (ψ j) = 1 := by simp
  have hMf : Measurable f := by
    have hX := bornClosedSiteProbe_measurable (d := 1) τ φ (bornSiteProfile_unit K a v)
    have hY := bornClosedSiteProbe_measurable (d := 1) τ₀ φ₀ (bornSiteProfile_unit H y v)
    have hZ := bornClosedSiteProbe_measurable (d := 1) τb none hn
    exact (((continuous_abs.measurable.comp hX.log).pow_const t).mul (hY.div hZ)).ennreal_ofReal
  change (∫⁻ b, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v
      ((gaussianGraphSplit G D p v).symm (r, b)))| ^ t *
        (bornDefectInsertion H y U₀ v ((gaussianGraphSplit G D p v).symm (r, b)) /
          bornBaselineInsertion U₀ v ((gaussianGraphSplit G D p v).symm (r, b))))
      ∂gaussianGraphSiteLaw G D p v) ≤ _
  calc
    _ = ∫⁻ b, f (reindexSample e b) ∂gaussianGraphSiteLaw G D p v := by
      apply lintegral_congr
      intro b
      dsimp only [bornDefectInsertion, bornBaselineInsertion, f, φ, φ₀, e]
      rw [hRead b, hRead₀ b, hReadb b]
      rfl
    _ = ∫⁻ x, f x ∂law (Fin p × (Fin 1 × OpenConfig S D)) :=
      (reindexSample_measurePreserving e).lintegral_comp hMf
    _ ≤ _ := denseBath_closedSite_bornTilt_abs_log_lintegral hp ht τ τ₀ τb hτ htτ hτ₀ htτ₀ hτb htτb
      φ φ₀ (bornSiteProfile_unit K a v) (bornSiteProfile_unit H y v)

/-- A finite bound on cross-ratio log moments depending only on the physical
dimension and the requested moment exponent. -/
def denseBathCrossRatioLogMomentBound (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ t) *
    (denseBathProjectedTiltLogMomentBound p t + denseBathProjectedTiltLogMomentBound p t)

theorem denseBathCrossRatioLogMomentBound_ne_top (p : ℕ) (t : ℝ) :
    denseBathCrossRatioLogMomentBound p t ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨denseBathProjectedTiltLogMomentBound_ne_top p t, denseBathProjectedTiltLogMomentBound_ne_top p t⟩)

/-- Higher logarithmic moments under the actual Born law, including when
the first hole belongs to either or both sharp outcome profiles. -/
theorem denseBath_bornDefectCrossRatio_logMoment (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V)
    (v w : V) (hv : v ∉ U) (hvw : v ≠ w) {t : ℝ} (ht : 0 < t) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    MemLp (fun z ↦ |Real.log (Q z)|) (ENNReal.ofReal t) ν ∧
      (∫ z, |Real.log (Q z)| ^ t ∂ν) ≤ (denseBathCrossRatioLogMomentBound p t).toReal :=
  bornDefectCrossRatio_bornTilt_logMoment_of_insertions hD hp H K y a U v w hv hvw ht
    (denseBathProjectedTiltLogMomentBound_ne_top p t) (fun U' hv' ↦
      denseBath_bornDefectInsertion_bornTilt_abs_log_lintegral hD hp H K y a U' v hv' ht)

end Graph

end PEPSProofs.ReadoutBorn

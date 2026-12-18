import PEPSProofs.DenseBathRowStep

/-! The two exterior ratios in the direct Born expansion (ext:sec:directbornsix).
Keep the true prefix to power (1-s)l. The ball and the trace have
different exponents, and all three contractions use the same sample. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D p : ℕ}

/-- One contraction ratio, to power -q. -/
def factor (H : Finset V) (y : H → Fin p) (X U T : Finset V) (q : ℝ)
    (z : gaussianGraphSamples G D p) :=
  bornTiltDeletionWeight H H y y X U T q 0 z

theorem factor_eq (H : Finset V) (y : H → Fin p) (X U T : Finset V) (q : ℝ)
    (z : gaussianGraphSamples G D p) :
    let F := partialContraction (bornDefectRows (gaussianGraphRows z) H y)
    factor H y X U T q z = ENNReal.ofReal ((F (X ∩ U) / F (X ∩ T)) ^ (-q)) := by
  simp [factor, bornTiltDeletionWeight]

theorem factor_power (H : Finset V) (y : H → Fin p) (X U T : Finset V) (q : ℝ)
    {a : ℝ} (ha : 0 ≤ a) (z : gaussianGraphSamples G D p) :
    factor H y X U T q z ^ a = factor H y X U T (q * a) z := by
  rw [factor_eq, factor_eq]
  have hn := div_nonneg (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) (X ∩ U))
    (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) (X ∩ T))
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn (-q)) ha, ← Real.rpow_mul hn, neg_mul]

theorem factor_moment (hD : D ≠ 0) (hp : 1 < p) (H : Finset V) (y : H → Fin p)
    (X U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) (q : ℝ)
    (hc : 0 ≤ q ∨ q ≤ -1)
    (hq : v ∈ X → q < (bornClosedSiteShape (D ^ S.card) (bornSiteProfile H y v) : ℝ)) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, factor H y X (insert v U) U q
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
        if v ∈ X then bornGammaMeanMoment (bornClosedSiteShape (D ^ S.card)
          (bornSiteProfile H y v)) (-q) else 1 := by
  classical
  have : NeZero p := ⟨by omega⟩
  filter_upwards [bornTiltDeletionStep_closed_ae hD (NeZero.ne p)
    H H y y X U v hv S hS q 0] with r ⟨T, B, Z, hT, ht, _, _, _, _, he⟩
  simp only [factor, he, Real.rpow_zero, mul_one]
  by_cases hx : v ∈ X
  · rw [ite_eq_left hx]
    simp only [ite_eq_left hx]
    exact bornClosedSiteProbe_rpow_lintegral_le_gamma (by positivity) T hT ht _
      (bornSiteProfile_unit H y v) (by rcases hc with h|h <;> [left; right] <;> linarith)
      (by linarith only [hq hx])
  simp [hx]

variable [NeZero p]

/-- The three surviving powers after cancellation of the true prefix. -/
def weight (H : Finset V) (y : H → Fin p) (X U T : Finset V) (s l : ℝ)
    (z : gaussianGraphSamples G D p) :=
  factor H y X U T (s * l) z *
  factor ∅ (fun _ ↦ (0 : Fin p)) Finset.univ U T l z *
  factor H y Finset.univ U T (-((1 - s) * l)) z

theorem weight_eq (H : Finset V) (y : H → Fin p) (X U T : Finset V) (s l : ℝ)
    (z : gaussianGraphSamples G D p) :
    let F := partialContraction (bornDefectRows (gaussianGraphRows z) H y)
    let Z := partialContraction (gaussianGraphRows z)
    weight H y X U T s l z =
      ENNReal.ofReal ((F (X ∩ U) / F (X ∩ T)) ^ (-(s * l))) *
      ENNReal.ofReal ((Z U / Z T) ^ (-l)) *
      ENNReal.ofReal ((F U / F T) ^ ((1 - s) * l)) := by
  have e : bornDefectRows (gaussianGraphRows z) ∅ (fun _ ↦ (0 : Fin p)) =
      gaussianGraphRows z := by
    funext v i
    simp [bornDefectRows]
  intro F Z
  rw [weight, factor_eq, factor_eq, factor_eq, e, Finset.univ_inter, Finset.univ_inter, neg_neg]

/-- Separate the probes only after fixing the common exterior. -/
theorem combine (H : Finset V) (y : H → Fin p) (X U T : Finset V) (v : V)
    (r : gaussianGraphOutsideSamples G D p v) {s l a b c x z u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : a + b + c ≤ 1)
    (hx : x * a = s * l) (hz : z * b = l) (hu : u * c = -((1 - s) * l))
    {A C B : ℝ≥0∞}
    (hA : (∫⁻ f, factor H y X U T x ((gaussianGraphSplit G D p v).symm (r, f))
      ∂gaussianGraphSiteLaw G D p v) ≤ A)
    (hC : (∫⁻ f, factor ∅ (fun _ ↦ (0 : Fin p)) Finset.univ U T z
      ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤ C)
    (hB : (∫⁻ f, factor H y Finset.univ U T u ((gaussianGraphSplit G D p v).symm (r, f))
      ∂gaussianGraphSiteLaw G D p v) ≤ B) :
    (∫⁻ f, weight H y X U T s l ((gaussianGraphSplit G D p v).symm (r, f))
      ∂gaussianGraphSiteLaw G D p v) ≤ A ^ a * C ^ b * B ^ c := by
  let e := fun f ↦ (gaussianGraphSplit G D p v).symm (r, f)
  have me : Measurable e := (gaussianGraphSplit G D p v).symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  have mf (K : Finset V) (t : K → Fin p) (P : Finset V) (q : ℝ) :
      Measurable (fun f ↦ factor K t P U T q (e f)) :=
    (bornTiltDeletionWeight_measurable K K t t P U T q 0).comp me
  have h := MixedProbe.interpolate (gaussianGraphSiteLaw G D p v) _ _ _
    (mf H y X x) (mf ∅ (fun _ ↦ 0) Finset.univ z) (mf H y Finset.univ u) ha hb hc hm
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' (mul_le_mul'
    (ENNReal.rpow_le_rpow hA ha) (ENNReal.rpow_le_rpow hC hb)) (ENNReal.rpow_le_rpow hB hc)))
  apply lintegral_congr
  intro f
  simp only [weight, factor_power _ _ _ _ _ _ ha, factor_power _ _ _ _ _ _ hb,
    factor_power _ _ _ _ _ _ hc, hx, hz, hu, e]

theorem fourth_le {f n : ℕ} (hf : 4 < f) (hn : f ≤ n) :
    bornGammaMeanMoment n (-4) ≤ ENNReal.ofReal (inverseFourth f) := by
  have e : bornGammaMeanMoment n (-4) = ENNReal.ofReal (inverseFourth n) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      denseBath_bornGammaMeanMoment_neg_nat (lt_of_lt_of_le hf hn)]
    norm_num [inverseFourth, Finset.prod_range_succ]
    congr 1
    ac_rfl
  rw [e]
  exact ENNReal.ofReal_le_ofReal (inverseFourth_weakly_decreasing
    (by exact_mod_cast hf) (by exact_mod_cast hn))

theorem second_le {f n : ℕ} (hf : 0 < f) (hn : f ≤ n) :
    bornGammaMeanMoment n 2 ≤ ENNReal.ofReal (1 / (f : ℝ) + 1) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hf hn)
  have h : Real.Gamma ((n : ℝ) + 2) = ((n : ℝ) + 1) * (n * Real.Gamma n) := by
    rw [show (n : ℝ) + 2 = n + 1 + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hp.ne']
  apply ENNReal.ofReal_le_ofReal
  rw [h, Real.rpow_two]
  refine le_trans (b := 1 / (n : ℝ) + 1) (le_of_eq ?_)
    (add_le_add_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)) _)
  field_simp [(Real.Gamma_pos_of_pos hp).ne']
  ring

/-- The unused fraction of the ball inverse moment pays for the
positive moment of the full prefix. No limit in the price is needed. -/
theorem absorb {A C P R s l : ℝ} (hA : 1 ≤ A) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hp : P ^ 2 ≤ A) (hr : A * C ≤ R ^ 4) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hl : 0 ≤ l) :
    ENNReal.ofReal A ^ (s * l / 4) * ENNReal.ofReal C ^ (l / 4) *
      ENNReal.ofReal P ^ ((1 - s) * l / 2) ≤ ENNReal.ofReal R ^ l := by
  have h := sub_nonneg.mpr hs₁
  have ha : 0 ≤ s * l / 4 := by positivity
  have hb : 0 ≤ (1 - s) * l / 4 := by positivity
  have hc : 0 ≤ l / 4 := by positivity
  rw [show (1 - s) * l / 2 = ((2 : ℕ) : ℝ) * ((1 - s) * l / 4) by push_cast; ring,
    ENNReal.rpow_natCast_mul, ← ENNReal.ofReal_pow hP]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hp) hb) _).trans ?_
  rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hb,
    show s * l / 4 + (1 - s) * l / 4 = l / 4 by ring, ← ENNReal.mul_rpow_of_nonneg _ _ hc,
    ← ENNReal.ofReal_mul (zero_le_one.trans hA)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr) hc).trans_eq ?_
  rw [ENNReal.ofReal_pow hR, ← ENNReal.rpow_natCast_mul]
  congr 1
  push_cast
  ring

theorem nonroot (hD : D ≠ 0) (hp : 1 < p) (H : Finset V) (y : H → Fin p)
    (X U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    {s R : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hR : 0 ≤ R)
    {m n : ℕ} (hm : 4 < m) (hn : 4 < n)
    (ht : m ≤ bornClosedSiteShape (D ^ S.card) (bornSiteProfile H y v))
    (hz : n ≤ p * D ^ S.card)
    (hP : (1 / (m : ℝ) + 1) ^ 2 ≤ inverseFourth m)
    (hprice : inverseFourth m * inverseFourth n ≤ R ^ 4) :
    let l := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, weight H y X (insert v U) U s l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
        ENNReal.ofReal R ^ l := by
  intro l
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁).1.le
  have h₁ := sub_nonneg.mpr hs₁
  have hm' : 4 < (bornClosedSiteShape (D ^ S.card) (bornSiteProfile H y v) : ℝ) :=
    by exact_mod_cast (hm.trans_le ht)
  have he : bornClosedSiteShape (D ^ S.card) (bornSiteProfile ∅ (fun _ ↦ (0 : Fin p)) v) =
      p * D ^ S.card := by simp [bornClosedSiteShape, bornSiteProfile]
  have hA := inverseFourth_one_le (by exact_mod_cast hm : (4 : ℝ) < m)
  filter_upwards [factor_moment hD hp H y X U v hv S hS 4 (by norm_num) (fun _ ↦ hm'),
    factor_moment hD hp ∅ (fun _ ↦ (0 : Fin p)) Finset.univ U v hv S hS 4 (by norm_num)
      (fun _ ↦ by rw [he]; exact_mod_cast hn.trans_le hz),
    factor_moment hD hp H y Finset.univ U v hv S hS (-2) (by norm_num) (fun _ ↦ by linarith)]
    with r ha hb hc
  simp only [he, Finset.mem_univ, ite_true, neg_neg] at hb hc
  refine le_trans ?_ (absorb hA (by positivity) hR hP hprice hs hs₁ hl)
  refine combine H y X _ _ v r (by positivity) (by positivity) (by positivity) ?_
    (by ring) (by ring) (by ring) (ha.trans ?_) (hb.trans (fourth_le hn hz))
    (hc.trans (second_le (by omega : 0 < m) ht))
  · have h : (2 - s) * l = 2 := mul_div_cancel₀ 2 (by linarith : (2 - s) ≠ 0)
    nlinarith
  split
  · exact fourth_le hm ht
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hA

/-- A single exterior root needs no closed leg. Its traced inverse moment
has order 8/(5-s), strictly below two even for qubits. -/
def rootCost (p : ℕ) (s : ℝ) : ℝ≥0∞ :=
  let l := 2 / (2 - s)
  bornGammaMeanMoment p (-(8 / (5 - s))) ^ ((5 - s) * l / 8) *
    (bornGammaMeanMoment 1 4 + bornGammaMeanMoment p 4) ^ ((1 - s) * l / 4)

theorem rootCost_ne_top (p : ℕ) {s : ℝ} (hs₁ : s < 1) : rootCost p s ≠ ⊤ := by
  have h₁ : 0 < 1 - s := by linarith
  have h₂ : 0 < 2 - s := by linarith
  have h₅ : 0 < 5 - s := by linarith
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))

theorem root (hD : D ≠ 0) (hp : 1 < p) (H : Finset V) (y : H → Fin p)
    (X U : Finset V) (v : V) (hv : v ∉ U) (hx : v ∉ X)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, weight H y X (insert v U) U s l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
        rootCost p s := by
  intro l
  have hl : 0 < l := (denseBath_holder_bounds hs₁.le).1
  have h₁ := sub_pos.mpr hs₁
  have h₅ : 0 < 5 - s := by linarith
  have hS : BornCommonClosed (G := G) v U ∅ := by simp [BornCommonClosed]
  have he : bornClosedSiteShape (D ^ (∅ : Finset (IncidentEdge G v)).card)
      (bornSiteProfile ∅ (fun _ ↦ (0 : Fin p)) v) = p := by
    simp [bornClosedSiteShape, bornSiteProfile]
  have hz : 8 / (5 - s) < (p : ℝ) := lt_of_lt_of_le
    ((div_lt_iff₀ h₅).mpr (by linarith) : 8 / (5 - s) < 2)
    (by exact_mod_cast (show 2 ≤ p by omega))
  filter_upwards [factor_moment hD hp H y X U v hv ∅ hS (8 * s / (1 - s))
      (Or.inl (by positivity)) (fun h ↦ (hx h).elim),
    factor_moment hD hp ∅ (fun _ ↦ (0 : Fin p)) Finset.univ U v hv ∅ hS (8 / (5 - s))
      (Or.inl (by positivity)) (fun _ ↦ by rw [he]; exact hz),
    factor_moment hD hp H y Finset.univ U v hv ∅ hS (-4) (by norm_num) (fun _ ↦ by
      exact lt_of_lt_of_le (by norm_num : (-4 : ℝ) < 0) (Nat.cast_nonneg _))] with r ha hb hc
  simp only [he, hx, Finset.mem_univ, ite_true, ite_false, neg_neg] at ha hb hc
  have h := combine H y X (insert v U) U v r (s := s) (l := l)
    (show 0 ≤ (1 - s) * l / 8 by positivity) (show 0 ≤ (5 - s) * l / 8 by positivity)
    (show 0 ≤ (1 - s) * l / 4 by positivity)
    (by have h : (2 - s) * l = 2 := mul_div_cancel₀ 2 (by linarith : (2 - s) ≠ 0)
        linarith)
    (by field_simp) (by field_simp) (by ring) ha hb hc
  rw [ENNReal.one_rpow, one_mul] at h
  refine h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _)
  simp only [Finset.card_empty, pow_zero, bornSiteProfile]
  split <;> simp only [bornClosedSiteShape, mul_one]
  · exact self_le_add_right _ _
  exact le_add_self

theorem weight_measurable (H : Finset V) (y : H → Fin p) (X U T : Finset V) (s l : ℝ) :
    Measurable (weight (G := G) (D := D) H y X U T s l) := by
  exact ((bornTiltDeletionWeight_measurable H H y y X U T _ 0).mul
    (bornTiltDeletionWeight_measurable ∅ ∅ (fun _ ↦ 0) (fun _ ↦ 0) Finset.univ U T _ 0)).mul
    (bornTiltDeletionWeight_measurable H H y y Finset.univ U T _ 0)

theorem weight_mul_ae (hD : D ≠ 0) (hp : 1 < p) (H : Finset V) (y : H → Fin p)
    (X U S T : Finset V) (s l : ℝ) :
    weight (G := G) (D := D) H y X U T s l =ᵐ[gaussianGraphLaw G D p]
      fun z ↦ weight H y X U S s l z * weight H y X S T s l z := by
  have e (K : Finset V) (a : K → Fin p) (Y : Finset V) (q : ℝ) :=
    bornTiltDeletionWeight_mul_ae (G := G) hD hp K K a a Y U S T q 0
  filter_upwards [e H y X (s * l), e ∅ (fun _ ↦ 0) Finset.univ l,
    e H y Finset.univ (-((1 - s) * l))] with z ht hz hb
  simp only [weight, factor, ht, hz, hb]
  ac_rfl

theorem weight_congr (H : Finset V) (y : H → Fin p) (X U T : Finset V) (s l : ℝ)
    (hT : T ⊆ U) (x z : gaussianGraphSamples G D p) (h : ∀ v ∈ U, x v = z v) :
    weight H y X U T s l x = weight H y X U T s l z := by
  simp only [weight, factor, bornTiltDeletionWeight_congr _ _ _ _ _ U T _ _ hT x z h]

/-- Apply the simultaneous step to the actual deletion plan, preserving
all exterior weights until the last integration. -/
theorem plan_bound (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset V) (y : H → Fin p) (X : Finset V) (s l : ℝ)
    (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (hStep : ∀ (v : V) (U : Finset V), v ∉ U → ∀ (S : Finset (IncidentEdge G v)),
      BornCommonClosed v U S → ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
        (∫⁻ f, weight H y X (insert v U) U s l
          ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤ c v U S)
    {U T : Finset V} (P : BornTiltDeletionPlan G U T)
    (W : gaussianGraphSamples G D p → ℝ≥0∞) (hW : Measurable W)
    (hExterior : ∀ z z', (∀ v ∉ U \ T, z v = z' v) → W z = W z') :
    (∫⁻ z, W z * weight H y X U T s l z ∂gaussianGraphLaw G D p) ≤
      P.cost c * ∫⁻ z, W z ∂gaussianGraphLaw G D p := by
  induction P with
  | stop U =>
    rw [BornTiltDeletionPlan.cost, one_mul]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
      gaussianGraph_bornDefect_ae_pos (G := G) hD (NeZero.ne p) H y] with z hF hH
    rw [weight_eq]
    simp only [div_self (hF U).ne', div_self (hH U).ne',
      div_self (hH (X ∩ U)).ne', Real.one_rpow, ENNReal.ofReal_one, mul_one]
  | @step U T v hv S hS P ih =>
    let μ := gaussianGraphLaw G D p
    let f := weight (G := G) (D := D) H y X (insert v U) U s l
    let W' z := W z * weight (G := G) (D := D) H y X U T s l z
    have hf : Measurable f := weight_measurable H y _ _ _ _ _
    have hW' : Measurable W' := hW.mul (weight_measurable H y _ _ _ _ _)
    have hT := P.final_subset_initial
    have hv' : v ∈ (insert v U) \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h ↦ hv (hT h)⟩
    have hW'Outside (r : gaussianGraphOutsideSamples G D p v) (f : gaussianGraphSiteSample G D p v) :
        W' ((gaussianGraphSplit G D p v).symm (r, f)) = W' ((gaussianGraphSplit G D p v).symm (r, 0)) := by
      let e := gaussianGraphSplit G D p v
      have hEq (w : V) (hw : w ≠ v) : e.symm (r, f) w = e.symm (r, 0) w :=
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, f) ⟨w, hw⟩).trans
          (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, 0) ⟨w, hw⟩).symm
      exact congrArg₂ (· * ·) (hExterior _ _ fun w hw ↦ hEq w (fun h ↦ hw (h.symm ▸ hv')))
        (weight_congr H y X U T s l hT _ _ fun w hw ↦ hEq w (fun h ↦ hv (h ▸ hw)))
    have hSplit : (fun z ↦ W z * weight H y X (insert v U) T s l z) =ᵐ[μ]
        fun z ↦ W' z * f z := by
      filter_upwards [weight_mul_ae (G := G) (D := D) hD hp H y X (insert v U) U T s l]
        with z hz
      rw [hz]
      dsimp only [W', f]
      ac_rfl
    have hSmall (z z' : gaussianGraphSamples G D p) (h : ∀ w ∉ U \ T, z w = z' w) : W z = W z' :=
      hExterior z z' fun w hw ↦ h w fun hw' ↦ hw ((Finset.sdiff_subset_sdiff_left T (Finset.subset_insert _ _)) hw')
    rw [lintegral_congr_ae hSplit, BornTiltDeletionPlan.cost]
    calc
      _ ≤ c v U S * ∫⁻ z, W' z ∂μ :=
        gaussianGraph_weightedFresh_lintegral_le v f W' hf hW' _ hW'Outside (hStep v U hv S hS)
      _ ≤ c v U S * (P.cost c * ∫⁻ z, W z ∂μ) := mul_le_mul_of_nonneg_left (ih hSmall) zero_le
      _ = _ := (mul_assoc _ _ _).symm

end PEPSProofs.ReadoutBorn.CheckerboardDirect

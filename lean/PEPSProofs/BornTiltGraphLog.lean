import PEPSProofs.BornTiltEstimate
import PEPSProofs.BornTiltDeletionRecursion
import PEPSProofs.BornTiltFreshReadout
import PEPSProofs.BornTiltLogMoment
import PEPSProofs.Cavity

/-! Uniform logarithmic moments on the original graph after a Born tilt. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

def bornDefectInsertion (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V)
    (z : gaussianGraphSamples G D p) : ℝ :=
  let F := partialContraction (bornDefectRows (gaussianGraphRows z) H y)
  F (insert v U) / F U

theorem bornDefectInsertion_measurable (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) :
    Measurable (bornDefectInsertion (G := G) (D := D) H y U v) :=
  (measurable_gaussianGraph_bornDefectContraction H (insert v U) y).div
    (measurable_gaussianGraph_bornDefectContraction H U y)

def bornBaselineInsertion (U : Finset V) (v : V) (z : gaussianGraphSamples G D p) : ℝ :=
  partialContraction (gaussianGraphRows z) (insert v U) / partialContraction (gaussianGraphRows z) U

set_option maxHeartbeats 800000 in
private theorem bornOrdinaryInsertion_conditional [NeZero p] (hD : D ≠ 0) (H : Finset V)
    (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U) (hH : v ∉ H) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      ∃ τ : Matrix (Fin (Fintype.card (SiteIndex G D v))) (Fin (Fintype.card (SiteIndex G D v))) ℂ,
        τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ a,
          bornDefectInsertion H y U v ((gaussianGraphSplit G D p v).symm (r, a)) = gaussianProbeTrace τ a := by
  filter_upwards [bornDefectCavity_trace_one_ae_outside hD (NeZero.ne p) H y U v hv] with r hτ
  let A₀ := bornDefectRows (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) H y
  let e := Fintype.equivFin (SiteIndex G D v)
  refine ⟨gaussianGraphCavityState A₀ U v, gaussianGraphCavityState_posSemidef _ _ _, ?_, ?_⟩
  · simpa only [gaussianGraphCavityState, Matrix.trace_submatrix_equiv, A₀] using hτ
  · intro a
    have heq : reindexSample ((Equiv.refl (Fin p)).prodCongr (e.symm.trans e)) a = a := by
      rw [Equiv.symm_trans_self]
      apply WithLp.ofLp_injective 2
      rfl
    have hRead : bornDefectInsertion H y U v ((gaussianGraphSplit G D p v).symm (r, a)) =
        bornSiteProbe (gaussianGraphCavityState A₀ U v) (bornSiteProfile H y v)
          (reindexSample ((Equiv.refl (Fin p)).prodCongr (e.symm.trans e)) a) :=
      bornDefectInsertion_split_fresh hD H y U v hv e r a
    rw [bornSiteProfile, dite_eq_right hH, bornSiteProbe, heq] at hRead
    exact hRead

private theorem bornBaselineInsertion_conditional [NeZero p] (hD : D ≠ 0) (hp : 1 < p)
    (U : Finset V) (v : V) (hv : v ∉ U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      ∃ τ : Matrix (Fin (Fintype.card (SiteIndex G D v))) (Fin (Fintype.card (SiteIndex G D v))) ℂ,
        τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ a,
          bornBaselineInsertion U v ((gaussianGraphSplit G D p v).symm (r, a)) = gaussianProbeTrace τ a := by
  filter_upwards [gaussianGraph_partialContractionOutside_ae_pos (G := G) hD hp U v hv] with r hr
  let A₀ := gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))
  refine ⟨gaussianGraphCavityState A₀ U v, gaussianGraphCavityState_posSemidef _ _ _,
    gaussianGraphCavityState_trace_one _ _ _ hv hr.ne', ?_⟩
  intro a
  exact gaussianGraph_readout_split_fresh U v hv hD r a

/-- Transfer a conditional fresh-site bound to the insertion under the
full Born history. The same split sample is passed to all three factors. -/
theorem bornDefectInsertion_bornTilt_abs_log_lintegral_of_fresh (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V) (v : V) (t : ℝ)
    (bound : ℝ≥0∞)
    (hC : let U₀ := (Finset.univ : Finset V).erase v
      ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
        (∫⁻ b, let z := (gaussianGraphSplit G D p v).symm (r, b)
          ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v z)| ^ t *
            (bornDefectInsertion H y U₀ v z / bornBaselineInsertion U₀ v z))
          ∂gaussianGraphSiteLaw G D p v) ≤ bound) :
    (∫⁻ z, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v z)| ^ t)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤ bound := by
  let μ := gaussianGraphLaw G D p
  let U₀ := (Finset.univ : Finset V).erase v
  let ext := fun z : gaussianGraphSamples G D p ↦ bornTiltWeight (gaussianGraphRows z) H U₀ y
  let W := fun z ↦ ENNReal.ofReal (ext z)
  let f := fun z : gaussianGraphSamples G D p ↦ |Real.log (bornDefectInsertion K a U v z)| ^ t
  let g := fun z : gaussianGraphSamples G D p ↦ bornDefectInsertion H y U₀ v z / bornBaselineInsertion U₀ v z
  let prod := fun z ↦ ENNReal.ofReal (f z * g z)
  have hf : Measurable f :=
    (continuous_abs.measurable.comp (bornDefectInsertion_measurable K a U v).log).pow_const t
  have hg : Measurable g := (bornDefectInsertion_measurable H y U₀ v).div
    ((measurable_gaussianGraph_partialContraction _).div (measurable_gaussianGraph_partialContraction _))
  have hW : Measurable W := (measurable_gaussianGraph_bornTiltWeight H U₀ y).ennreal_ofReal
  have hloc := gaussianGraph_bornTilt_localize (G := G) (D := D) hD hp H {v} y
    (fun j ↦ if j = 0 then U₀ else Finset.univ) 1 (by simp [U₀, Finset.sdiff_singleton_eq_erase]) (by simp)
  have hOutside (r : gaussianGraphOutsideSamples G D p v) (b : gaussianGraphSiteSample G D p v) :
      W ((gaussianGraphSplit G D p v).symm (r, b)) = W ((gaussianGraphSplit G D p v).symm (r, 0)) := by
    apply congrArg ENNReal.ofReal
    have heq (w : V) (hw : w ∉ ({v} : Finset V)) :
        (gaussianGraphSplit G D p v).symm (r, b) w = (gaussianGraphSplit G D p v).symm (r, 0) w :=
      (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p)
        v (r, b) ⟨w, fun h ↦ hw (Finset.mem_singleton.mpr h)⟩).trans
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p)
          v (r, 0) ⟨w, fun h ↦ hw (Finset.mem_singleton.mpr h)⟩).symm
    simpa only [ext, U₀, Finset.sdiff_singleton_eq_erase] using hloc.2.2.1 _ _ heq
  have hFactor : ∀ᵐ z ∂μ, bornTiltWeight (gaussianGraphRows z) H Finset.univ y = ext z * g z := by
    filter_upwards [hloc.2.2.2] with z hz
    simpa only [g, ext, U₀, bornDefectInsertion, bornBaselineInsertion, Finset.sdiff_singleton_eq_erase,
      Finset.prod_range_one, zero_add, Nat.one_ne_zero, ite_false, ite_true, Finset.insert_erase (Finset.mem_univ v)] using hz
  have hNonneg (z : gaussianGraphSamples G D p) : 0 ≤ f z := Real.rpow_nonneg (abs_nonneg _) _
  have hWeq : (∫⁻ z, ENNReal.ofReal (f z) ∂gaussianGraphBornTilt (G := G) (D := D) H y) =
      ∫⁻ z, W z * prod z ∂μ := by
    rw [gaussianGraphBornTilt, lintegral_withDensity_eq_lintegral_mul μ
      (measurable_gaussianGraph_bornTiltWeight H Finset.univ y).ennreal_ofReal hf.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [hFactor] with z hz
    have hExt : 0 ≤ ext z := bornTiltWeight_nonneg _ _ _ _
    simp only [Pi.mul_apply, W, prod, hz, ENNReal.ofReal_mul hExt, ENNReal.ofReal_mul (hNonneg z)]
    ac_rfl
  have hMass : (∫⁻ z, W z ∂μ) = 1 := gaussianGraph_bornTiltWeight_lintegral hD hp H U₀ y
  change (∫⁻ z, ENNReal.ofReal (f z) ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤ _
  rw [hWeq]
  have hBound := gaussianGraph_weightedFresh_lintegral_le v prod W ((hf.mul hg).ennreal_ofReal) hW _ hOutside hC
  rwa [hMass, mul_one] at hBound

/-- The uniform logarithmic moment of a single ordinary insertion under
one fixed Born history. The fresh vertex is unmeasured in both profiles. -/
theorem bornDefectInsertion_bornTilt_abs_log_lintegral (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V)
    (v : V) (hv : v ∉ U) (hH : v ∉ H) (hK : v ∉ K) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v z)| ^ t)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤ bornTiltLogMomentBound p t := by
  let _ : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  apply bornDefectInsertion_bornTilt_abs_log_lintegral_of_fresh hD hp H K y a U v t
  let U₀ := (Finset.univ : Finset V).erase v
  have hv₀ : v ∉ U₀ := Finset.notMem_erase _ _
  filter_upwards [bornOrdinaryInsertion_conditional hD K a U v hv hK,
    bornOrdinaryInsertion_conditional hD H y U₀ v hv₀ hH,
    bornBaselineInsertion_conditional hD hp U₀ v hv₀] with r hτ hτ₀ hτb
  obtain ⟨τ, hτ, htτ, hRead⟩ := hτ
  obtain ⟨τ₀, hτ₀, htτ₀, hRead₀⟩ := hτ₀
  obtain ⟨τb, hτb, htτb, hReadb⟩ := hτb
  change (∫⁻ b, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U v
      ((gaussianGraphSplit G D p v).symm (r, b)))| ^ t *
        (bornDefectInsertion H y U₀ v ((gaussianGraphSplit G D p v).symm (r, b)) /
          bornBaselineInsertion U₀ v ((gaussianGraphSplit G D p v).symm (r, b))))
      ∂gaussianGraphSiteLaw G D p v) ≤ _
  simpa only [hRead, hRead₀, hReadb, gaussianGraphSiteLaw] using
    gaussianProbeTrace_bornTilt_abs_log_lintegral hp ht τ τ₀ τb hτ htτ hτ₀ htτ₀ hτb htτb

/-- A dimension-independent bound constant at fixed physical dimension
and moment exponent for the two ordinary insertions in a cross-ratio. -/
def bornCrossRatioLogBound (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ t) * (bornTiltLogMomentBound p t + bornTiltLogMomentBound p t)

/-- Two insertion estimates under a common Born law bound the higher
logarithmic moment of their cross-ratio. -/
theorem bornDefectCrossRatio_bornTilt_logMoment_of_insertions (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V)
    (v w : V) (hv : v ∉ U) (hvw : v ≠ w) {t : ℝ} (ht : 0 < t)
    {bound : ℝ≥0∞} (hBound : bound ≠ ∞)
    (hInsertion : ∀ U' : Finset V, v ∉ U' →
      (∫⁻ z, ENNReal.ofReal (|Real.log (bornDefectInsertion K a U' v z)| ^ t)
        ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤ bound) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    MemLp (fun z ↦ |Real.log (Q z)|) (ENNReal.ofReal t) ν ∧
      (∫ z, |Real.log (Q z)| ^ t ∂ν) ≤ (ENNReal.ofReal ((2 : ℝ) ^ t) * (bound + bound)).toReal := by
  intro ν Q
  let L := fun z ↦ |Real.log (Q z)|
  let A := fun z : gaussianGraphSamples G D p ↦ |Real.log (bornDefectInsertion K a (insert w U) v z)|
  let B := fun z : gaussianGraphSamples G D p ↦ |Real.log (bornDefectInsertion K a U v z)|
  let c := ENNReal.ofReal ((2 : ℝ) ^ t)
  have hv' : v ∉ insert w U := by simp [hv, hvw]
  have hAC : ν ≪ gaussianGraphLaw G D p := withDensity_absolutelyContinuous _ _
  have hL : Measurable L := continuous_abs.measurable.comp (measurable_bornDefectCrossRatio K a U v w).log
  have hA : Measurable (fun z ↦ ENNReal.ofReal (A z ^ t)) :=
    ((continuous_abs.measurable.comp (bornDefectInsertion_measurable K a (insert w U) v).log).pow_const _).ennreal_ofReal
  have hB : Measurable (fun z ↦ ENNReal.ofReal (B z ^ t)) :=
    ((continuous_abs.measurable.comp (bornDefectInsertion_measurable K a U v).log).pow_const _).ennreal_ofReal
  have hpoint : ∀ᵐ z ∂ν, ENNReal.ofReal (L z ^ t) ≤ c * (ENNReal.ofReal (A z ^ t) + ENNReal.ofReal (B z ^ t)) := by
    filter_upwards [hAC.ae_le (gaussianGraph_bornDefect_ae_pos hD (zero_lt_one.trans hp).ne' K a)] with z hz
    have htri : L z ≤ A z + B z := by
      dsimp only [L, Q, bornDefectCrossRatio, A, B, bornDefectInsertion]
      rw [log_cross_ratio (hz _).ne' (hz _).ne' (hz _).ne' (hz _).ne']
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _
    calc
      _ ≤ ENNReal.ofReal ((A z + B z) ^ t) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) htri ht.le)
      _ ≤ _ := by
        have hAz : 0 ≤ A z := abs_nonneg _
        have hBz : 0 ≤ B z := abs_nonneg _
        rw [← ENNReal.ofReal_rpow_of_nonneg (add_nonneg hAz hBz) ht.le, ENNReal.ofReal_add hAz hBz,
          ← ENNReal.ofReal_rpow_of_nonneg hAz ht.le, ← ENNReal.ofReal_rpow_of_nonneg hBz ht.le]
        simpa only [c, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le, ENNReal.ofReal_ofNat] using
          ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (ENNReal.ofReal (A z)) (ENNReal.ofReal (B z)) ht.le
  have hMoment : (∫⁻ z, ENNReal.ofReal (L z ^ t) ∂ν) ≤ ENNReal.ofReal ((2 : ℝ) ^ t) * (bound + bound) := by
    refine (lintegral_mono_ae hpoint).trans ?_
    have hAB : Measurable (fun z ↦ ENNReal.ofReal (A z ^ t) + ENNReal.ofReal (B z ^ t)) := hA.add hB
    rw [lintegral_const_mul _ hAB, lintegral_add_left hA]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hInsertion (insert w U) hv') (hInsertion U hv)) zero_le
  have hFin : ENNReal.ofReal ((2 : ℝ) ^ t) * (bound + bound) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hBound, hBound⟩)
  have hLp : MemLp L (ENNReal.ofReal t) ν := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [ht]) ENNReal.ofReal_ne_top hL.aestronglyMeasurable,
      ENNReal.toReal_ofReal ht.le]
    simp_rw [Real.enorm_eq_ofReal_abs, L, abs_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ht.le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ht.le) (ne_top_of_le_ne_top hFin hMoment)
  refine ⟨hLp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg (Real.log (Q z))) t)
    (hL.pow_const t).aestronglyMeasurable]
  exact ENNReal.toReal_mono hFin hMoment

/-- The higher logarithmic moment in `ext:prop:tilted`, uniformly over
actual masks and fixed history labels, when the first hole is ordinary. -/
theorem bornDefectCrossRatio_bornTilt_logMoment (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U : Finset V)
    (v w : V) (hv : v ∉ U) (hvw : v ≠ w) (hH : v ∉ H) (hK : v ∉ K) {t : ℝ} (ht : 0 < t) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    MemLp (fun z ↦ |Real.log (Q z)|) (ENNReal.ofReal t) ν ∧
      (∫ z, |Real.log (Q z)| ^ t ∂ν) ≤ (bornCrossRatioLogBound p t).toReal :=
  bornDefectCrossRatio_bornTilt_logMoment_of_insertions hD hp H K y a U v w hv hvw ht
    (bornTiltLogMomentBound_ne_top p t) (fun U' hv' ↦
      bornDefectInsertion_bornTilt_abs_log_lintegral hD hp H K y a U' v hv' hH hK ht)

end PEPSProofs.ReadoutBorn

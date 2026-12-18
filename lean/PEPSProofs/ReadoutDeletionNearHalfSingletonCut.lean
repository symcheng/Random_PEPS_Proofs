import PEPSProofs.ReadoutDeletionNearHalfSingleton
import PEPSProofs.ReadoutDeletionNearHalfSupport
import PEPSProofs.ReadoutDeletionNearHalfSingletonCharge

/-! Pointwise single-site cavity costs in the conditional-cut format
of the direct Born estimate. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem deletionForwardRatio_rpow_eq_inverse {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (U T : Finset V) (x : gaussianGraphSamples G D 2)
    {p : ℝ} (hp : 0 ≤ p) :
    deletionForwardRatio q h U T x ^ p =
      ENNReal.ofReal ((deletionContraction q h U x / deletionContraction q h T x) ^ (-p)) := by
  have hU : 0 ≤ deletionContraction q h U x := contraction_nonneg _ hq hq₁ _ _
  have hT : 0 ≤ deletionContraction q h T x := contraction_nonneg _ hq hq₁ _ _
  rw [deletionForwardRatio, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hT hU) hp,
    Real.rpow_neg (div_nonneg hU hT), ← Real.inv_rpow (div_nonneg hU hT), inv_div]

private theorem readoutCut_singleton_patch (v : V) (x : ReadoutCutInside G D {v})
    (y : ReadoutCutOutside G D {v}) :
    (readoutCutIso G D {v}).symm (x, y) = (gaussianGraphSplit G D 2 v).symm
      ((fun w ↦ y ⟨w.val, by simpa using w.property⟩), x ⟨v, Finset.mem_singleton_self v⟩) := by
  let r : gaussianGraphOutsideSamples G D 2 v := fun w ↦ y ⟨w.val, by simpa using w.property⟩
  let a := x ⟨v, Finset.mem_singleton_self v⟩
  change (readoutCutIso G D {v}).symm (x, y) = (gaussianGraphSplit G D 2 v).symm (r, a)
  funext w
  by_cases hw : w = v
  · subst w
    rw [readoutCutIso_symm_inside _ _ _ ⟨v, Finset.mem_singleton_self v⟩]
    exact (splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 2) v (r, a)).symm
  · have hmem : w ∉ ({v} : Finset V) := by simpa using hw
    rw [readoutCutIso_symm_outside _ _ _ ⟨w, hmem⟩]
    exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, a) ⟨w, hw⟩).symm

private theorem readoutCut_singleton_eval_measurePreserving (v : V) :
    MeasurePreserving (fun x : ReadoutCutInside G D {v} ↦ x ⟨v, Finset.mem_singleton_self v⟩)
      (readoutCutInsideLaw G D {v}) (gaussianGraphSiteLaw G D 2 v) := by
  let _ : Fintype {w // w ∈ ({v} : Finset V)} := Subtype.fintype (fun w ↦ w ∈ ({v} : Finset V))
  exact measurePreserving_eval (fun w : {w // w ∈ ({v} : Finset V)} ↦ gaussianGraphSiteLaw G D 2 w.val)
    ⟨v, Finset.mem_singleton_self v⟩

set_option maxHeartbeats 1600000 in
/-- With the original independent tensors, a traced singleton in the
core or at a leaf has the manuscript's conditional ratio cost. -/
theorem readoutCut_traced_singleton_moments {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U) (htr : h v = none)
    (S : Finset (IncidentEdge G v)) (hd : 3 < 2 * D ^ S.card)
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val) :
    let K₂ := ENNReal.ofReal (readoutGammaSecond (2 * D ^ S.card : ℕ))
    let K₃ := ENNReal.ofReal (readoutGammaThird (2 * D ^ S.card : ℕ))
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h (insert v U) U 2 K₂ ∧
      ReadoutCutRatioMoment (G := G) (D := D) {v} q h (insert v U) U (8 / 3)
        (K₂ ^ (1 / 3 : ℝ) * K₃ ^ (2 / 3 : ℝ)) := by
  classical
  intro K₂ K₃
  let e := readoutCutIso G D {v}
  let μ := readoutCutInsideLaw G D {v}
  let ν := readoutCutOutsideLaw G D {v}
  let f := deletionContraction (G := G) (D := D) q h U
  have hfm : Measurable f := deletionContraction_measurable _ _ _
  have hAe : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) := by
    have hGlobal : ∀ᵐ x ∂gaussianGraphLaw G D 2, 0 < f x :=
      (gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD).mono fun x hx ↦ hx h U
    exact ((readoutCutIso_measurePreserving (G := G) D {v}).symm e).quasiMeasurePreserving.ae hGlobal
  have hm : Measurable (fun z ↦ f (e.symm z)) := hfm.comp e.symm.measurable
  have hExterior : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 < f (e.symm (x, y)) :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun x y ↦ 0 < f (e.symm (x, y)))
      (measurableSet_lt measurable_const hm)).mp (Measure.ae_ae_of_ae_prod hAe)
  have hCharges : ∀ᵐ y ∂ν,
      (∫⁻ x, deletionForwardRatio q h (insert v U) U (e.symm (x, y)) ^ (2 : ℝ) ∂μ) ≤ K₂ ∧
      (∫⁻ x, deletionForwardRatio q h (insert v U) U (e.symm (x, y)) ^ (8 / 3 : ℝ) ∂μ) ≤
        K₂ ^ (1 / 3 : ℝ) * K₃ ^ (2 / 3 : ℝ) := by
    filter_upwards [hExterior] with y hy
    obtain ⟨x₀, hx₀⟩ := hy.exists
    let r : gaussianGraphOutsideSamples G D 2 v := fun w ↦ y ⟨w.val, by simpa using w.property⟩
    let d (x : gaussianGraphSiteSample G D 2 v) := (gaussianGraphSplit G D 2 v).symm (r, x)
    have hDen : f (d 0) = f (e.symm (x₀, y)) := by
      rw [show e.symm (x₀, y) = d (x₀ ⟨v, Finset.mem_singleton_self v⟩) from readoutCut_singleton_patch v x₀ y]
      apply deletionContraction_congr
      intro w hw
      have hne : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨w, hne⟩).trans
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v
          (r, x₀ ⟨v, Finset.mem_singleton_self v⟩) ⟨w, hne⟩).symm
    have hpos : 0 < contraction (gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, 0))) q h U := by
      change 0 < f (d 0)
      rw [hDen]
      exact hx₀
    have hBound := gaussianGraph_traced_cavity_second_and_core hq.le hq₁.le hD h U v hv htr S hd hS r hpos.ne'
    let ev (x : ReadoutCutInside G D {v}) := x ⟨v, Finset.mem_singleton_self v⟩
    have hEval : MeasurePreserving ev μ (gaussianGraphSiteLaw G D 2 v) := readoutCut_singleton_eval_measurePreserving v
    have hI (p : ℝ) (hp : 0 ≤ p) :
        (∫⁻ x, deletionForwardRatio q h (insert v U) U (e.symm (x, y)) ^ p ∂μ) =
          ∫⁻ x, ENNReal.ofReal ((deletionContraction q h (insert v U) (d x) /
            deletionContraction q h U (d x)) ^ (-p)) ∂gaussianGraphSiteLaw G D 2 v := by
      have hEq (x : ReadoutCutInside G D {v}) : e.symm (x, y) = d (ev x) :=
        readoutCut_singleton_patch v x y
      have hm' : Measurable d := (gaussianGraphSplit G D 2 v).symm.measurable.comp (measurable_const.prodMk measurable_id)
      have hFam : Measurable (fun x ↦ ENNReal.ofReal ((deletionContraction q h (insert v U) (d x) /
          deletionContraction q h U (d x)) ^ (-p))) :=
        ((((deletionContraction_measurable q h (insert v U)).comp hm').div (hfm.comp hm')).pow_const _).ennreal_ofReal
      simp_rw [hEq, deletionForwardRatio_rpow_eq_inverse hq.le hq₁.le _ _ _ _ hp]
      exact hEval.lintegral_comp hFam
    exact ⟨(hI 2 (by norm_num)).trans_le hBound.1, (hI (8 / 3) (by norm_num)).trans_le hBound.2⟩
  exact ⟨hCharges.mono fun _ h ↦ h.1, hCharges.mono fun _ h ↦ h.2⟩

end PEPSProofs.ReadoutBorn

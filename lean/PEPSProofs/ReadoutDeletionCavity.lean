import PEPSProofs.ReadoutDeletionFubini
import PEPSProofs.ReadoutCavityGraph
import PEPSProofs.ReadoutPositive

/-! Lift the manuscript's fixed-cavity costs to conditional estimates on
the original noisy Gaussian contraction, keeping an arbitrary exterior
weight as a factor. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

def deletionContraction (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V)
    (x : gaussianGraphSamples G D 2) : ℝ :=
  contraction (gaussianGraphRows x) q h U

theorem deletionContraction_congr (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V)
    {x y : gaussianGraphSamples G D 2} (hxy : ∀ v ∈ U, x v = y v) :
    deletionContraction q h U x = deletionContraction q h U y := by
  have hOp : weightedOperators (gaussianGraphRows x) (effectWeight q h) U =
      weightedOperators (gaussianGraphRows y) (effectWeight q h) U := by
    funext v
    by_cases hv : v ∈ U
    · simp [weightedOperators, weightedGram, gaussianGraphRows, hv, hxy v hv]
    · simp [weightedOperators, hv]
  unfold deletionContraction contraction contractWeights
  rw [hOp]

theorem deletionContraction_measurable (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V) :
    Measurable (deletionContraction (G := G) (D := D) q h U) := by
  have hW (v : V) (i j : SiteIndex G D v) :
      Measurable (fun x : gaussianGraphSamples G D 2 ↦
        weightedOperators (gaussianGraphRows x) (effectWeight q h) U v i j) := by
    by_cases hv : v ∈ U
    · simp only [weightedOperators, hv, ite_true, weightedGram, Matrix.of_apply]
      fun_prop
    · simp only [weightedOperators, hv, ite_false]
      exact measurable_const
  change Measurable (fun x : gaussianGraphSamples G D 2 ↦ contraction (gaussianGraphRows x) q h U)
  simp only [contraction, contractWeights, normalizedContraction, doubleContraction, Complex.re_sum]
  exact (Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_prod _ fun v _ ↦ hW v (atSite v a) (atSite v b))).div_const _

def deletionCavityCost (h : V → Option (Fin 2)) (v : V) (S : Finset (IncidentEdge G v)) (D : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (inverseFourth (if h v = none then (2 * D ^ S.card : ℕ) else (D ^ S.card : ℕ)))

theorem deletionCavity_extended_conditional_ae {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hd : 4 < D ^ S.card)
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 2 v,
      (∫⁻ x, seedInverseFourth
        (deletionContraction q h (insert v U) ((gaussianGraphSplit G D 2 v).symm (r, x)) /
          deletionContraction q h U ((gaussianGraphSplit G D 2 v).symm (r, x)))
          ∂gaussianGraphSiteLaw G D 2 v) ≤ deletionCavityCost h v S D := by
  let μ := gaussianGraphOutsideLaw G D 2 v
  let ν := gaussianGraphSiteLaw G D 2 v
  let e := gaussianGraphSplit G D 2 v
  let f := deletionContraction (G := G) (D := D) q h U
  let g := deletionContraction (G := G) (D := D) q h (insert v U)
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 2) v).symm e
  have hp : ∀ᵐ z ∂gaussianGraphLaw G D 2, 0 < f z ∧ 0 < g z :=
    (gaussianGraph_contraction_ae_pos hq hq₁ hD).mono (fun _ hpos ↦ ⟨hpos _ _, hpos _ _⟩)
  have hp' : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) ∧ 0 < g (e.symm z) := he.quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp'] with r hr
  have h0 : f (e.symm (r, 0)) ≠ 0 := by
    obtain ⟨a, ha⟩ := hr.exists
    have hc : f (e.symm (r, 0)) = f (e.symm (r, a)) := by
      apply deletionContraction_congr
      intro w hw
      have hwv : w ≠ v := fun he ↦ hv (he ▸ hw)
      exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨w, hwv⟩).trans
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, a) ⟨w, hwv⟩).symm
    exact (hc.trans_ne ha.1.ne')
  let R (a : gaussianGraphSiteSample G D 2 v) := g (e.symm (r, a)) / f (e.symm (r, a))
  have hR : ∀ᵐ a ∂ν, 0 < R a := hr.mono fun _ hpos ↦ div_pos hpos.2 hpos.1
  have hE : (fun a ↦ seedInverseFourth (R a)) =ᵐ[ν] fun a ↦ ENNReal.ofReal ((R a ^ 4)⁻¹) := by
    filter_upwards [hR] with a ha
    rw [seedInverseFourth_eq_of_pos ha, inv_pow]
  have ⟨hI, hM, hT⟩ := gaussianGraph_noisy_cavity_inverse_fourth hq.le hq₁.le hD h U v hv S hd hS r h0
  change Integrable (fun a ↦ (R a ^ 4)⁻¹) ν at hI
  change (∫ a, (R a ^ 4)⁻¹ ∂ν) ≤ _ at hM
  change h v = none → (∫ a, (R a ^ 4)⁻¹ ∂ν) ≤ _ at hT
  change (∫⁻ a, seedInverseFourth (R a) ∂ν) ≤ _
  rw [lintegral_congr_ae hE,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)]
  by_cases hnone : h v = none
  · simpa only [deletionCavityCost, hnone, ite_true] using ENNReal.ofReal_le_ofReal (hT hnone)
  · simpa only [deletionCavityCost, hnone, ite_false] using ENNReal.ofReal_le_ofReal hM

theorem deletionCavity_weighted_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hd : 4 < D ^ S.card)
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val)
    (W : gaussianGraphSamples G D 2 → ℝ≥0∞) (hW : Measurable W)
    (hExterior : ∀ r a, W ((gaussianGraphSplit G D 2 v).symm (r, a)) =
      W ((gaussianGraphSplit G D 2 v).symm (r, 0))) :
    (∫⁻ x, W x * seedInverseFourth (deletionContraction q h (insert v U) x / deletionContraction q h U x)
        ∂gaussianGraphLaw G D 2) ≤ deletionCavityCost h v S D * ∫⁻ x, W x ∂gaussianGraphLaw G D 2 := by
  let e := gaussianGraphSplit G D 2 v
  let μ := gaussianGraphOutsideLaw G D 2 v
  let ν := gaussianGraphSiteLaw G D 2 v
  let f (z : gaussianGraphOutsideSamples G D 2 v × gaussianGraphSiteSample G D 2 v) :=
    seedInverseFourth (deletionContraction q h (insert v U) (e.symm z) /
      deletionContraction q h U (e.symm z))
  let g (r : gaussianGraphOutsideSamples G D 2 v) := W (e.symm (r, 0))
  have hg : Measurable g := hW.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hf : Measurable f := seedInverseFourth_measurable.comp
    (((deletionContraction_measurable _ _ _).div (deletionContraction_measurable _ _ _)).comp e.symm.measurable)
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 2) v).symm e
  have hProd : ∀ z, W (e.symm z) = g z.1 := fun z ↦ hExterior z.1 z.2
  have hIg : (∫⁻ z, W (e.symm z) ∂μ.prod ν) = ∫⁻ r, g r ∂μ := by
    simp_rw [hProd]
    have hgm : Measurable (fun z : gaussianGraphOutsideSamples G D 2 v × gaussianGraphSiteSample G D 2 v ↦ g z.1) :=
      hg.comp measurable_fst
    rw [lintegral_prod _ hgm.aemeasurable]
    let _ : IsProbabilityMeasure ν :=
      inferInstanceAs (IsProbabilityMeasure (law (Fin 2 × Fin (Fintype.card (SiteIndex G D v)))))
    simp
  have hFun : Measurable (fun x : gaussianGraphSamples G D 2 ↦
      W x * seedInverseFourth (deletionContraction q h (insert v U) x / deletionContraction q h U x)) :=
    hW.mul (seedInverseFourth_measurable.comp
      ((deletionContraction_measurable _ _ _).div (deletionContraction_measurable _ _ _)))
  rw [← he.lintegral_comp hFun, ← he.lintegral_comp hW, hIg]
  change (∫⁻ z, W (e.symm z) * f z ∂μ.prod ν) ≤ _
  simp_rw [hProd]
  exact readout_weighted_lintegral_prod_bound μ ν f hf g hg _
    (deletionCavity_extended_conditional_ae hq hq₁ hD h U v hv S hd hS)

end PEPSProofs.ReadoutBorn

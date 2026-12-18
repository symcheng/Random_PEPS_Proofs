import PEPSProofs.ReadoutDeletionNearHalfSingleMoments
import PEPSProofs.ReadoutCavityGraph

/-! Native fully traced Gaussian singleton and leaf costs at the
two inverse orders used in the eight-copy direct Born proof. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem closedTracedProbe_inverse_integral_power {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} (hd : 0 < p * d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1)
    (m : ℕ) (K : ℝ≥0∞)
    (hColumn : (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-(m : ℝ))) ∂law (Fin (p * d))) ≤ K) :
    (∫⁻ x, ENNReal.ofReal (closedTracedProbe (p := p) (d := d) τ x ^ (-(m : ℝ)))
      ∂law (Fin p × (Fin d × I))) ≤ K := by
  let e : (Fin p × (Fin d × I)) ≃ Fin (p * d) × I :=
    (Equiv.prodAssoc (Fin p) (Fin d) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))
  have he := reindexSample_measurePreserving e
  have hm : Measurable (fun x : Sample (Fin (p * d) × I) ↦
      ENNReal.ofReal (gaussianProbeTrace τ x ^ (-(m : ℝ)))) :=
    ((measurable_gaussianProbeTrace τ).pow_const _).ennreal_ofReal
  change (∫⁻ x, (fun x : Sample (Fin (p * d) × I) ↦
    ENNReal.ofReal (gaussianProbeTrace τ x ^ (-(m : ℝ)))) (reindexSample e x)
    ∂law (Fin p × (Fin d × I))) ≤ K
  rw [he.lintegral_comp hm]
  exact gaussianProbeTrace_inverse_integral_power hd τ hτ h_trace m K hColumn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

set_option maxHeartbeats 1600000 in
/-- The same original Gaussian cavity ratios at orders two and eight
thirds, conditional on every exterior with positive outside contraction.
A fully traced inserted site contributes both physical rows to each
closed virtual register. -/
theorem gaussianGraph_traced_cavity_second_and_core {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U) (htr : h v = none)
    (S : Finset (IncidentEdge G v)) (hd : 3 < 2 * D ^ S.card)
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val)
    (r : gaussianGraphOutsideSamples G D 2 v)
    (hr : contraction (gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, 0))) q h U ≠ 0) :
    let ratio (x : gaussianGraphSiteSample G D 2 v) :=
      let A := gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, x))
      contraction A q h (insert v U) / contraction A q h U
    let K₂ := ENNReal.ofReal (readoutGammaSecond (2 * D ^ S.card : ℕ))
    let K₃ := ENNReal.ofReal (readoutGammaThird (2 * D ^ S.card : ℕ))
    (∫⁻ x, ENNReal.ofReal (ratio x ^ (-2 : ℝ)) ∂gaussianGraphSiteLaw G D 2 v) ≤ K₂ ∧
      (∫⁻ x, ENNReal.ofReal (ratio x ^ (-(8 / 3) : ℝ)) ∂gaussianGraphSiteLaw G D 2 v) ≤
        K₂ ^ (1 / 3 : ℝ) * K₃ ^ (2 / 3 : ℝ) := by
  classical
  intro ratio K₂ K₃
  obtain ⟨τ, hτ, ht, heq⟩ := gaussianGraph_noisy_fixed_cavity_probe hq hq₁ hD h U v hv S hS r hr
  let μ := gaussianGraphSiteLaw G D 2 v
  let ν := law (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D))
  let f := closedTracedProbe (d := D ^ S.card) (p := 2) τ
  have hCard : Fintype.card (ClosedConfig S D) = D ^ S.card := by simp [ClosedConfig]
  let closed : ClosedConfig S D ≃ Fin (D ^ S.card) := (Fintype.equivFin _).trans (finCongr hCard)
  let idx : SiteIndex G D v ≃ Fin (D ^ S.card) × OpenConfig S D :=
    (closedOpenConfig S D).trans (closed.prodCongr (Equiv.refl _))
  let e := (Equiv.refl (Fin 2)).prodCongr ((Fintype.equivFin _).symm.trans idx)
  have hw : effectWeight q h v = fun _ ↦ (2 : ℝ)⁻¹ := by funext s; norm_num [effectWeight, htr]
  have hTraced (x : Sample (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D))) :
      closedWeightedProbe τ (fun _ ↦ (2 : ℝ)⁻¹) x = f x :=
    (closedTracedProbe_eq_closedWeightedProbe (p := 2) τ x).symm
  have hEq (x : gaussianGraphSiteSample G D 2 v) : ratio x = f (reindexSample e x) := by
    have hx := heq x
    dsimp only at hx
    rw [hw, hTraced] at hx
    exact hx
  have he : MeasurePreserving (reindexSample e) μ ν := reindexSample_measurePreserving _
  have hfm : Measurable f :=
    (measurable_gaussianProbeTrace τ).comp (reindexSample_measurePreserving _).measurable
  have hRm : Measurable ratio := by
    rw [show ratio = fun x ↦ f (reindexSample e x) from funext hEq]
    exact hfm.comp he.measurable
  have hIntegral (m : ℕ) : (∫⁻ x, ENNReal.ofReal (ratio x ^ (-(m : ℝ))) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x ^ (-(m : ℝ))) ∂ν := by
    simp_rw [hEq]
    exact he.lintegral_comp ((hfm.pow_const _).ennreal_ofReal)
  have h2 := (hIntegral 2).trans_le (closedTracedProbe_inverse_integral_power (by omega : 0 < 2 * D ^ S.card)
    τ hτ ht 2 K₂ (by simpa only [Nat.cast_ofNat] using (gaussianColumn_inverse_second_lintegral (by omega : 2 < 2 * D ^ S.card)).le))
  have h3 := (hIntegral 3).trans_le (closedTracedProbe_inverse_integral_power (by omega : 0 < 2 * D ^ S.card)
    τ hτ ht 3 K₃ (by simpa only [Nat.cast_ofNat] using (gaussianColumn_inverse_third_lintegral hd).le))
  have hNN : ∀ᵐ x ∂μ, 0 ≤ ratio x := ae_of_all _ fun _ ↦
    div_nonneg (contraction_nonneg _ hq hq₁ _ _) (contraction_nonneg _ hq hq₁ _ _)
  have h2' : (∫⁻ x, ENNReal.ofReal (ratio x ^ (-2 : ℝ)) ∂μ) ≤ K₂ := h2
  have h3' : (∫⁻ x, ENNReal.ofReal (ratio x ^ (-3 : ℝ)) ∂μ) ≤ K₃ := h3
  exact ⟨h2', readout_inverse_core_interpolation μ ratio hRm K₂ K₃ h2' h3' hNN⟩

end PEPSProofs.ReadoutBorn

import PEPSProofs.CheckerboardSevenBondSample

/-! Conditional fourth-moment estimate on the selected squares.
No independence of the two inverse ratios is assumed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped ENNReal
open TNLean.PEPS (TorusVertex torusGraph)

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "halo" => checkerboardSevenFaceHalo (L := L)
local notation "Sample" => gaussianGraphSamples Γ D 2
local notation "μ" => gaussianGraphLaw Γ D 2

def fourth (D : ℕ) [NeZero D] (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) :=
  ∫⁻ z, magnitude h B S v z ^ (4 : ℕ) ∂gaussianGraphLaw Γ D 2

def holderBound (M A Z : ℝ≥0∞) :=
  M ^ (1 / 4 : ℝ) * (A ^ (3 / 8 : ℝ) * Z ^ (3 / 8 : ℝ))

theorem fourth_inside (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) (hv : v ∈ S)
    (u : ReadoutCutOutside Γ D (halo S)) :
    (∫⁻ x, magnitude h B S v ((readoutCutIso Γ D (halo S)).symm (x, u)) ^ (4 : ℕ)
      ∂readoutCutInsideLaw Γ D (halo S)) = fourth D h B S v := by
  apply readoutCut_inside_integral_eq (halo S) (fun z ↦ magnitude h B S v z ^ (4 : ℕ))
    ((measurable_magnitude h B S v).pow_const _)
  exact fun x y he ↦ congrArg (· ^ (4 : ℕ)) (magnitude_inside h B S v hv x y he)

def integrand (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) (z : Sample) :=
  magnitude h B S v z *
    (deletionForwardRatio 0 h B (B ∩ exterior S) z *
      deletionForwardRatio 0 (fun _ ↦ none) Finset.univ (exterior S) z)

theorem measurable_integrand (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) :
    Measurable (integrand (D := D) h B S v) :=
  (measurable_magnitude h B S v).mul
    ((deletionForwardRatio_measurable _ _ _ _).mul (deletionForwardRatio_measurable _ _ _ _))

theorem conditional_bound (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) (hv : v ∈ S)
    {A Z : ℝ≥0∞}
    (ha : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 h
      B (B ∩ exterior S) (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (fun _ ↦ none)
      Finset.univ (exterior S) (8 / 3) Z) :
    ∀ᵐ u ∂readoutCutOutsideLaw Γ D (halo S),
      (∫⁻ x, integrand h B S v ((readoutCutIso Γ D (halo S)).symm (x, u))
        ∂readoutCutInsideLaw Γ D (halo S)) ≤ holderBound (fourth D h B S v) A Z := by
  filter_upwards [ha, hz] with u hu hu'
  let e := readoutCutIso Γ D (halo S)
  let f (x : ReadoutCutInside Γ D (halo S)) := e.symm (x, u)
  have hf : Measurable f := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hh := readout_nearHalf_coreHolder (readoutCutInsideLaw Γ D (halo S))
    (magnitude h B S v ∘ f) (deletionForwardRatio 0 h B (B ∩ exterior S) ∘ f)
    (deletionForwardRatio 0 (fun _ ↦ none) Finset.univ (exterior S) ∘ f)
    ((measurable_magnitude h B S v).comp hf)
    ((deletionForwardRatio_measurable _ _ _ _).comp hf)
    ((deletionForwardRatio_measurable _ _ _ _).comp hf)
  exact hh.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (fourth_inside h B S v hv u).le (by norm_num : 0 ≤ (1 / 4 : ℝ)))
    (mul_le_mul' (ENNReal.rpow_le_rpow hu (by norm_num : 0 ≤ (3 / 8 : ℝ)))
      (ENNReal.rpow_le_rpow hu' (by norm_num : 0 ≤ (3 / 8 : ℝ)))))

theorem tilted_bound (H : Finset TV) (y : H → Fin 2) (B S : Finset TV) (v : TV)
    (hv : v ∈ S)
    {A Z : ℝ≥0∞}
    (ha : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (history H y)
      B (B ∩ exterior S) (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (fun _ ↦ none)
      Finset.univ (exterior S) (8 / 3) Z) :
    (∫⁻ z, tilt H S y z * integrand (history H y) B S v z ∂μ) ≤
      holderBound (fourth D (history H y) B S v) A Z := by
  obtain ⟨hm, he, hone⟩ := tilt_properties (D := D) H S y
  have hb := readoutCut_weighted_bound (halo S) (integrand (history H y) B S v)
    (tilt H S y) (measurable_integrand _ _ _ _) hm he _
    (conditional_bound (history H y) B S v hv ha hz)
  rwa [hone, mul_one] at hb

theorem contribution_mean (H : Finset TV) (y : H → Fin 2) (B S : Finset TV) (v : TV)
    (hv : v ∈ S)
    {A Z : ℝ≥0∞}
    (ha : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (history H y)
      B (B ∩ exterior S) (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (fun _ ↦ none)
      Finset.univ (exterior S) (8 / 3) Z) :
    (∫⁻ z, ENNReal.ofReal (contribution (gaussianGraphRows z) H y v B S) ∂μ) ≤
      holderBound (fourth D (history H y) B S v) A Z := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (tilted_bound H y B S v hv ha hz)
  filter_upwards [CheckerboardDirect.sharp_pos (G := Γ) (NeZero.ne D)] with z hp
  exact contribution_eq H y v B S z hp

end PEPSProofs.ReadoutBorn.CheckerboardSeven

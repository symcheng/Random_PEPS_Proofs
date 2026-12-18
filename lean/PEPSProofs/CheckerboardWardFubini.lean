import PEPSProofs.CheckerboardWardRestrict

/-! Average over white unitaries before integrating the Gaussian draw.
Only the real readout must depend measurably on both variables. Each
individual rotation may use its own measure-preserving witness. -/

open MeasureTheory TopologicalSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {Ω K : Type*} [MeasurableSpace Ω] [TopologicalSpace K] [MetrizableSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure K) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem cbWard_preserved_integral {R : Ω → Ω} (hr : MeasurePreserving R μ μ)
    {f : Ω → ℝ} (hf : Measurable f) : (∫ z, f (R z) ∂μ) = ∫ z, f z ∂μ := by
  rw [← integral_map hr.aemeasurable hf.aestronglyMeasurable, hr.map_eq]

theorem cbWard_average_preserving {f : Ω → ℝ} {g : K → Ω → ℝ}
    (hf : Measurable f) (hi : Integrable f μ) (hc : ∀ z, Continuous fun u ↦ g u z)
    (hr : ∀ u, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ g u = f ∘ R) :
    Integrable (fun z ↦ ∫ u, g u z ∂ν) μ ∧
    (∫ z, ∫ u, g u z ∂ν ∂μ) = ∫ z, f z ∂μ := by
  have hm : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable hc
    intro u
    obtain ⟨R, hR, he⟩ := hr u
    rw [he]
    exact hf.comp hR.measurable
  have ht (u) : Integrable (g u) μ ∧ (∫ z, ‖g u z‖ ∂μ) = (∫ z, ‖f z‖ ∂μ) ∧
      (∫ z, g u z ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, he⟩ := hr u
    rw [he]
    exact ⟨hR.integrable_comp_of_integrable hi, cbWard_preserved_integral hR hf.norm,
      cbWard_preserved_integral hR hf⟩
  have hg : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦ (ht u).1, ?_⟩
    simp only [Function.uncurry_apply_pair, (ht _).2.1]
    exact integrable_const _
  refine ⟨hg.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hg]
  simp_rw [(ht _).2.2]
  simp

theorem cbWard_average_le {f p : Ω → ℝ} {g q : K → Ω → ℝ}
    (hf : Measurable f) (hp : Measurable p) (hi : Integrable f μ)
    (hi' : Integrable (fun z ↦ p z * f z) μ)
    (hc : ∀ z, Continuous fun u ↦ g u z) (hc' : ∀ z, Continuous fun u ↦ q u z)
    (hr : ∀ u, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ g u = f ∘ R ∧ q u = p ∘ R)
    {a : ℝ} (hb : ∀ᵐ z ∂μ, (∫ u, q u z * g u z ∂ν) ≤ a * ∫ u, g u z ∂ν) :
    (∫ z, p z * f z ∂μ) ≤ a * ∫ z, f z ∂μ := by
  obtain ⟨h₁, e₁⟩ := cbWard_average_preserving ν hf hi hc fun u ↦ by
    obtain ⟨R, hR, he, _⟩ := hr u
    exact ⟨R, hR, he⟩
  obtain ⟨h₂, e₂⟩ := cbWard_average_preserving ν (hp.mul hf) hi'
    (g := fun u z ↦ q u z * g u z) (fun z ↦ (hc' z).mul (hc z)) fun u ↦ by
      obtain ⟨R, hR, he, he'⟩ := hr u
      exact ⟨R, hR, by rw [he, he']; rfl⟩
  simp only [Pi.mul_apply] at e₂
  rw [← e₁, ← e₂, ← integral_const_mul]
  exact integral_mono_ae h₂ (h₁.const_mul a) hb

open Matrix Finset

open FrontierFive (Cut)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V) (keep : Bool) (J : Finset V)
  {r : ℕ} (h : H → Fin r)

theorem cbWard_continuous_component (z : gaussianGraphSamples G 6 r) :
    Continuous (cbWardRotatedComponent c x hx H U B keep J h z) := by
  unfold cbWardRotatedComponent cbWardChildError
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ cbWard_continuous_error _ _)

theorem cbWard_measurable_component :
    Measurable (cbWardComponent c x H U B keep J h) := by
  let d := c.child x J keep
  have hm : Measurable (fun z : gaussianGraphSamples G 6 r ↦
      d.selectedState (bornDefectRows (gaussianGraphRows z) H h) U -
        d.selectedState (bornDefectRows (gaussianGraphRows z) H h) B) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact ((measurable_bornDefect_selectedState d H U h).eval_matrix (i := i) (j := j)).sub
      ((measurable_bornDefect_selectedState d H B h).eval_matrix (i := i) (j := j))
  unfold cbWardComponent Cut.observedErrorAt
  refine (measurable_gaussianGraph_bornTiltWeight H _ h).mul ?_
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  exact ((continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2).measurable.comp hm

set_option maxHeartbeats 800000 in
theorem cbWard_component_of_rotation (hd : 1 < r) (hJ : J ⊆ c.freshNeighbors x)
    (h3 : (c.freshNeighbors x).card = 3) {T : Finset V} (hT : c.freshNeighbors x ⊆ T)
    (A : gaussianGraphSamples G 6 r → SiteRows G 6 r)
    (ht : ∀ᵐ z ∂gaussianGraphLaw G 6 r, ((c.fullDeletion x).cutGram (A z) T).trace ≠ 0)
    (hp : Measurable fun z ↦ ‖cbWardInput c x hx (A z) T‖ ^ 2)
    (hr : ∀ W : HigherWard.Rotations (c.FreshEdge x) r,
      ∃ R, MeasurePreserving R (gaussianGraphLaw G 6 r) (gaussianGraphLaw G 6 r) ∧
        ∀ z, cbWardRotatedComponent c x hx H U B keep J h z W =
          cbWardComponent c x H U B keep J h (R z) ∧
          cbWardWhitePurity (cbWardChildDensity c x hx (A z) T) W =
          ‖cbWardInput c x hx (A (R z)) T‖ ^ 2) :
    let μ := gaussianGraphLaw G 6 r
    let p := fun z ↦ ‖cbWardInput c x hx (A z) T‖ ^ 2
    let f := cbWardComponent c x H U B keep J h
    (∫ z, p z * f z ∂μ) ≤ cbWardRowPrice r false J.card * ∫ z, f z ∂μ ∧
    (∫ z, p z ^ 2 * f z ∂μ) ≤ cbWardRowPrice r true J.card * ∫ z, f z ∂μ := by
  intro μ p f
  let ν := cbWardHaar (c.FreshEdge x) (HigherWard.White r)
  let q := fun W z ↦ cbWardWhitePurity (cbWardChildDensity c x hx (A z) T) W
  let g := fun W z ↦ cbWardRotatedComponent c x hx H U B keep J h z W
  have hi := cbWard_component_integrable hd c x H U B keep J h
  have hf := cbWard_measurable_component c x H U B keep J h
  have hg := cbWard_continuous_component c x hx H U B keep J h
  have hq (z) : Continuous (fun W ↦ q W z) := cbWard_continuous_purity _
  have hs := cbWard_signal hi hp (ae_of_all _ fun z ↦ cbWard_input_range c x hx (A z) T)
  let _ : MetrizableSpace (Matrix (HigherWard.White r) (HigherWard.White r) ℂ) :=
    inferInstanceAs (MetrizableSpace ((HigherWard.White r) → (HigherWard.White r) → ℂ))
  let _ : MetrizableSpace (unitaryGroup (HigherWard.White r) ℂ) :=
    MetrizableSpace.subtype (unitaryGroup (HigherWard.White r) ℂ : Set (Matrix (HigherWard.White r) (HigherWard.White r) ℂ))
  constructor
  · refine cbWard_average_le ν (g := g) (q := q) hf hp hi hs.1 hg hq ?_ ?_
    · intro W
      obtain ⟨R, hR, he⟩ := hr W
      exact ⟨R, hR, funext fun z ↦ (he z).1, funext fun z ↦ (he z).2⟩
    · filter_upwards [ht] with z hz
      exact (cbWard_rotated_component_bound c x hx H U B keep J h z hd hJ h3 hT (A z) hz).1
  · refine cbWard_average_le ν (g := g) (q := fun W z ↦ q W z ^ 2) hf (hp.pow_const 2)
      hi hs.2 hg (fun z ↦ (hq z).pow 2) ?_ ?_
    · intro W
      obtain ⟨R, hR, he⟩ := hr W
      exact ⟨R, hR, funext fun z ↦ (he z).1, funext fun z ↦ congrArg (· ^ 2) (he z).2⟩
    · filter_upwards [ht] with z hz
      exact (cbWard_rotated_component_bound c x hx H U B keep J h z hd hJ h3 hT (A z) hz).2

end PEPSProofs.ReadoutBorn

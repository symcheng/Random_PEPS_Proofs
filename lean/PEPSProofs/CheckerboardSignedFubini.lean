import PEPSProofs.CheckerboardSignedTransport
import PEPSProofs.CheckerboardSquareIntegrability

/-! Integrate the transported readouts, keeping the mixed and site variables together. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {Ω Γ K Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace K]
  [MeasurableSpace Λ] {μ : Measure Ω} {σ : Measure Γ} {ν : Measure K} {ρ : Measure Λ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] in
theorem cbSigned_pull_integral {f : Γ → ℝ} (hi : Integrable f σ)
    {R : Ω → Γ} (hr : MeasurePreserving R μ σ) :
    (∫ z, f (R z) ∂μ) = ∫ y, f y ∂σ := by
  have hm : AEStronglyMeasurable f (μ.map R) := hr.map_eq.symm ▸ hi.aestronglyMeasurable
  rw [← integral_map hr.aemeasurable hm, hr.map_eq]

omit [IsProbabilityMeasure σ] in
theorem cbSigned_preserving_average {f : Γ → ℝ} {g : K × Ω → ℝ}
    (hi : Integrable f σ) (hm : Measurable g)
    (hr : ∀ q, ∃ R : Ω → Γ, MeasurePreserving R μ σ ∧ ∀ z, g (q, z) = f (R z)) :
    Integrable g (ν.prod μ) ∧ (∫ p, g p ∂ν.prod μ) = ∫ y, f y ∂σ := by
  have ht (q) : Integrable (fun z ↦ g (q, z)) μ ∧
      (∫ z, ‖g (q, z)‖ ∂μ) = (∫ y, ‖f y‖ ∂σ) ∧
      (∫ z, g (q, z) ∂μ) = ∫ y, f y ∂σ := by
    obtain ⟨R, hR, he⟩ := hr q
    simp_rw [he]
    exact ⟨hR.integrable_comp_of_integrable hi, cbSigned_pull_integral hi.norm hR,
      cbSigned_pull_integral hi hR⟩
  have hg : Integrable g (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun q ↦ (ht q).1, ?_⟩
    simp_rw [(ht _).2.1]
    exact integrable_const _
  refine ⟨hg, ?_⟩
  rw [integral_prod _ hg]
  simp_rw [(ht _).2.2]
  simp

omit [IsProbabilityMeasure σ] in
theorem cbSigned_nested_average {f : Γ → ℝ} {g : Ω × K × Λ → ℝ}
    (hi : Integrable f σ) (hm : Measurable g)
    (hr : ∀ q, ∃ R : Ω × Λ → Γ, MeasurePreserving R (μ.prod ρ) σ ∧
      ∀ z, g (z.1, q, z.2) = f (R z)) :
    Integrable g (μ.prod (ν.prod ρ)) ∧ (∫ p, g p ∂μ.prod (ν.prod ρ)) = ∫ y, f y ∂σ := by
  let S (p : K × Ω × Λ) := (p.2.1, p.1, p.2.2)
  have hs : MeasurePreserving S (ν.prod (μ.prod ρ)) (μ.prod (ν.prod ρ)) := by
    exact (measurePreserving_prodAssoc μ ν ρ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
        ((measurePreserving_prodAssoc ν μ ρ).symm MeasurableEquiv.prodAssoc))
  obtain ⟨hg, he⟩ := cbSigned_preserving_average (ν := ν) hi (hm.comp hs.measurable) hr
  have h₁ : Integrable g (μ.prod (ν.prod ρ)) := by
    rw [← hs.map_eq, integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable]
    exact hg
  exact ⟨h₁, (cbSigned_pull_integral h₁ hs).symm.trans he⟩

open FrontierFive (Cut indexedObservable)
open FrontierHaar CheckerboardStar
open FrontierTracelessBasis (Direction)
open FrontierParseval (readRight)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) {p : ℕ} (h : H → Fin p)
  (z : gaussianGraphSamples G 6 p)

private abbrev Spect (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}

variable (U U' : Spect c x)

theorem cbSigned_joint_integral (hp : 1 < p) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U.val) (hb : x ∈ U'.val) :
    let M := (gaussianGraphLaw G 6 p).prod ((checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x))
    Integrable (fun p ↦ cbSigned_joint c x hx H h p.1 U U' p.2) M ∧
      (∫ p, cbSigned_joint c x hx H h p.1 U U' p.2 ∂M) =
        ∫ z, checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h z ∂gaussianGraphLaw G 6 p := by
  let _ : NeZero p := ⟨by omega⟩
  intro M
  have hi : Integrable (checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h) (gaussianGraphLaw G 6 p) :=
    checkerboard_cross_integrable
      (fun z ↦ checkerboardLocalSquares c x hx (gaussianGraphRows z) H U.val U'.val h)
      (checkerboard_matrix_integrable (by decide : 4 ≤ 6) hp c x hx hsel H _ _ h hu hb)
      (checkerboard_scalar_integrable (by decide : 4 ≤ 6) hp c x hx hsel H _ _ h hu hb)
      (checkerboard_local_total (D := 6) hp c x hx H _ _ hu hb h).1
  refine cbSigned_nested_average hi (cbSigned_joint_measurable c x hx H h U U') ?_
  intro Q
  obtain ⟨R, hR, hr⟩ := cbSigned_transport c x hx H h Q
  refine ⟨_, (cbWard_replace_preserving G x p).comp (hR.prod (MeasurePreserving.id _)), fun p ↦ ?_⟩
  exact cbSigned_cross_resample c x hx H h p.1 U U' Q hu hb (R p.1) (hr p.1) p.2

def cbSigned_exterior_cross :=
  ∫ q, cbSigned_joint c x hx H h z U U' q ∂(checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x)

def cbSigned_exterior_energy :=
  bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h * cbSigned_projection c x hx H h z U U'

theorem cbSigned_energy_integral (hp : 1 < p) :
    Integrable (fun z ↦ cbSigned_exterior_energy c x hx H h z U U') (gaussianGraphLaw G 6 p) ∧
      (∫ z, cbSigned_exterior_energy c x hx H h z U U' ∂gaussianGraphLaw G 6 p) =
        ∫ z, checkerboardInputScore c x hx H U.val U'.val true h z ∂gaussianGraphLaw G 6 p := by
  let _ : NeZero p := ⟨by omega⟩
  let ν := checkerboardMixedSpectatorHaarLaw c x H 6 p
  have hi := (checkerboard_input_weighted (D := 6) hp c x hx H U.val U'.val true h).1
  have hs := cbSigned_preserving_average (ν := ν) (μ := gaussianGraphLaw G 6 p) hi
    (cbSigned_project_measurable c x hx H h U U') (by
      intro Q
      obtain ⟨R, hR, hr⟩ := cbSigned_transport c x hx H h Q
      exact ⟨R, hR, fun z ↦ cbSigned_energy_transport c x hx H h z U U' Q (R z) (hr z)⟩)
  have he : (fun z ↦ cbSigned_exterior_energy c x hx H h z U U') =
      fun z ↦ ∫ Q, cbSigned_energy c x hx H h z U U' Q ∂ν := by
    funext z
    dsimp only [cbSigned_exterior_energy, cbSigned_projection, cbSigned_energy]
    rw [integral_const_mul]
  rw [he]
  exact ⟨hs.1.integral_prod_right, (integral_prod_symm _ hs.1).symm.trans hs.2⟩

theorem cbSigned_cross_integral (hp : 1 < p) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U.val) (hb : x ∈ U'.val) :
    Integrable (fun z ↦ cbSigned_exterior_cross c x hx H h z U U') (gaussianGraphLaw G 6 p) ∧
      (∫ z, cbSigned_exterior_cross c x hx H h z U U' ∂gaussianGraphLaw G 6 p) =
        ∫ z, checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h z ∂gaussianGraphLaw G 6 p := by
  obtain ⟨hi, he⟩ := cbSigned_joint_integral c x hx H h U U' hp hsel hu hb
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans he⟩

end PEPSProofs.ReadoutBorn

import PEPSProofs.LowCornerPurityRotation
import PEPSProofs.FrontierGaussianReadout

/-! Purity-weighted Gaussian child error for all three low corners.
The rotation law is independent of the sample. Each fixed rotation
has a measure-preserving witness common to every input state. -/

open MeasureTheory TopologicalSpace Matrix Finset PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius Kronecker
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)

variable {Ω K : Type*} [MeasurableSpace Ω] [TopologicalSpace K] [MetrizableSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure K) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem preserved_integral {R : Ω → Ω} (hr : MeasurePreserving R μ μ)
    {f : Ω → ℝ} (hf : Measurable f) : (∫ z, f (R z) ∂μ) = ∫ z, f z ∂μ := by
  rw [← integral_map hr.aemeasurable hf.aestronglyMeasurable, hr.map_eq]

private theorem average_preserving {f : Ω → ℝ} {g : K → Ω → ℝ}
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
    exact ⟨hR.integrable_comp_of_integrable hi, preserved_integral hR hf.norm,
      preserved_integral hR hf⟩
  have hg : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦ (ht u).1, ?_⟩
    simp only [Function.uncurry_apply_pair, (ht _).2.1]
    exact integrable_const _
  refine ⟨hg.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hg]
  simp_rw [(ht _).2.2]
  simp

private theorem average_le {f p : Ω → ℝ} {g q : K → Ω → ℝ}
    (hf : Measurable f) (hp : Measurable p) (hi : Integrable f μ)
    (hi' : Integrable (fun z ↦ p z * f z) μ)
    (hc : ∀ z, Continuous fun u ↦ g u z) (hc' : ∀ z, Continuous fun u ↦ q u z)
    (hr : ∀ u, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ g u = f ∘ R ∧ q u = p ∘ R)
    {a : ℝ} (hb : ∀ᵐ z ∂μ, (∫ u, q u z * g u z ∂ν) ≤ a * ∫ u, g u z ∂ν) :
    (∫ z, p z * f z ∂μ) ≤ a * ∫ z, f z ∂μ := by
  obtain ⟨h₁, e₁⟩ := average_preserving ν hf hi hc fun u ↦ by
    obtain ⟨R, hR, he, _⟩ := hr u
    exact ⟨R, hR, he⟩
  obtain ⟨h₂, e₂⟩ := average_preserving ν (hp.mul hf) hi'
    (g := fun u z ↦ q u z * g u z) (fun z ↦ (hc' z).mul (hc z)) fun u ↦ by
      obtain ⟨R, hR, he, he'⟩ := hr u
      exact ⟨R, hR, by rw [he, he']; rfl⟩
  simp only [Pi.mul_apply] at e₂
  rw [← e₁, ← e₂, ← integral_const_mul]
  exact integral_mono_ae h₂ (h₁.const_mul a) hb

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)

variable (W : Rotations (c.FreshEdge x) D p)

theorem wireK_spin (M : FreshJoint (c.FreshEdge x) D p) :
    wireK c x W * M * (wireK c x W)ᴴ = spin W M := by
  have he : wireK c x W = (rectKronecker (fun i ↦ (W i).val))ᴴ := by
    rw [Matrix.rectKronecker_conjTranspose]
    rfl
  rw [he, Matrix.conjTranspose_conjTranspose]
  rfl

def Conjugate (A A' : SiteRows G D p) (U : Finset V) : Prop :=
  childState c x hx A' U = wireKOld c x W * childState c x hx A U * (wireKOld c x W)ᴴ

theorem purity_conjugate (A A' : SiteRows G D p) (U : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hr : Conjugate c x hx W A A' U) :
    ‖reduced (spin W (childDensity c x hx A U))‖ ^ 2 = ‖inputDensity c x hx A' U‖ ^ 2 := by
  unfold Conjugate at hr
  rw [← child_purity c x hx A' hU, childDensity,
    childDensity, hr, wireKOld, Matrix.partialTraceRight_kronecker_conj_of_right_isometry
      _ _ (by simp), wireK_spin]

theorem error_conjugate (A A' : SiteRows G D p) (U B : Finset V) (k : Bool) (J : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hu : Conjugate c x hx W A A' U) (hb : Conjugate c x hx W A A' B) :
    rotatedError (freshMask c x hx J) (childSignals c x hx A U B k) W =
      (c.child x J k).observedErrorAt A' B U := by
  unfold Conjugate at hu hb
  rw [← child_observed c x hx J k A' U B hU hB]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [childSignals, childSignals, childSignal, childSignal, hu, hb,
    ← sub_mul, ← mul_sub, wireKOld, read_conjugate, wireK_spin]

theorem measurable_gaussianErrorAt (U U' : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      c.observedErrorAt (gaussianGraphRows z) U U') := by
  let F (X : Operator (c.SelectedEdge → Fin D)) := ∑ j, ‖(X * c.selectedProduct j).trace‖ ^ 2
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2
  have hm : Measurable (fun z : gaussianGraphSamples G D p ↦
      c.selectedState (gaussianGraphRows z) U' - c.selectedState (gaussianGraphRows z) U) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact ((c.measurable_gaussianSelectedState U').eval_matrix (i := i) (j := j)).sub
      ((c.measurable_gaussianSelectedState U).eval_matrix (i := i) (j := j))
  exact hF.measurable.comp hm

theorem measurable_inputPurity (T : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      ‖inputDensity c x hx (gaussianGraphRows z) T‖ ^ 2) := by
  simp only [Matrix.frobenius_norm_sq_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_inputDensity c x hx T).eval_matrix (i := i) (j := j)).norm.pow_const 2

attribute [local instance] rotation_metrizable

set_option maxHeartbeats 1600000 in
/-- The common Gaussian change of variables turns the product Haar
estimate into a comparison with the actual child error. The purity
profile may be either error profile or any other containing all the
fresh neighbours. -/
theorem gaussian_weighted (h : Pair D p) (U U' T : Finset V) (keep : Bool)
    {J : Finset V} (hJ : J ⊆ c.freshNeighbors x)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T) :
    let μ := gaussianGraphLaw G D p
    let f := fun z : gaussianGraphSamples G D p ↦
      (c.child x J keep).observedErrorAt (gaussianGraphRows z) U U'
    let q := fun z : gaussianGraphSamples G D p ↦ ‖inputDensity c x hx (gaussianGraphRows z) T‖ ^ 2
    Integrable (fun z ↦ q z * f z) μ ∧
      (∫ z, q z * f z ∂μ) ≤ gain D (c.freshNeighbors x).card J.card *
        (c.child x J keep).gaussianErrorMean (D := D) (p := p) U U' := by
  intro μ f q
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  have hp : 1 < p := h.bounds.2.2.1
  have hf : Measurable f := measurable_gaussianErrorAt _ U U'
  have hq : Measurable q := measurable_inputPurity c x hx T
  have hi : Integrable f μ := (c.child x J keep).integrable_gaussianErrorAt hp U U'
  have hi' : Integrable (fun z ↦ q z * f z) μ := by
    refine hi.norm.mono' (hq.mul hf).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have ht : q z ∈ Set.Icc (0 : ℝ) 1 := input_range c x hx (gaussianGraphRows z) T
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  let A (z : gaussianGraphSamples G D p) := childDensity c x hx (gaussianGraphRows z) T
  let X (z : gaussianGraphSamples G D p) := childSignals c x hx (gaussianGraphRows z) U' U keep
  let ν := rotationLaw (c.FreshEdge x) D p
  let g := fun W z ↦ rotatedError (freshMask c x hx J) (X z) W
  let P := fun W z ↦ ‖reduced (spin W (A z))‖ ^ 2
  refine ⟨hi', average_le ν (g := g) (q := P) hf hq hi hi'
    (fun z ↦ rotatedError_continuous _ _) (fun z ↦ rotatedPurity_continuous h _) ?_ ?_⟩
  · intro W
    obtain ⟨R,hR,he⟩ := graph_rotation c x hx W
    refine ⟨R, hR, funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · exact error_conjugate c x hx W _ _ U' U keep J hU' hU (he U' hU' z) (he U hU z)
    · exact purity_conjugate c x hx W _ _ T hT (he T hT z)
  · filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with z hz
    obtain ⟨ha,ht⟩ := child_density c x hx (gaussianGraphRows z) hT (hz _ _)
    have hb := rotation_sum h (freshMask c x hx J) (A z) (X z) ha ht
      (child_signals_hermitian c x hx (gaussianGraphRows z) U' U keep)
    rw [fresh_card c x hx, mask_card c x hx hJ] at hb
    exact hb

end PEPSProofs.LowCorner

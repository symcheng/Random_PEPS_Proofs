import PEPSProofs.BiasConstantDeletion
import PEPSProofs.BiasConstantNativeProjection
import PEPSProofs.BiasConstantPairLaw
import PEPSProofs.BiasConstantProjection

/-! Scalar input and its transfer to an arbitrary exterior environment in
`bias:eq:pairedprojection`. The scale ρ is the square root of a in the paper. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

def scalarDenom (p : ℂ × ℂ) : ℝ :=
  Complex.normSq (1 + p.1) + Complex.normSq p.2

def inversePower (p : ℂ × ℂ) : ℝ := (1 / scalarDenom p) ^ (3 / 2 : ℝ)

def scaledPair (ρ : ℝ) (z : Sample (Fin 2)) : ℂ × ℂ :=
  ((ρ : ℂ) * coordinate 0 z, (ρ : ℂ) * coordinate 1 z)

/-- Exactly the q = 3/2 scalar estimate in `bias:eq:scalarmeaninverse`. -/
def ScalarMoment : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → Integrable (inversePower ∘ scaledPair ρ) (law (Fin 2)) ∧
    (∫ z, inversePower (scaledPair ρ z) ∂law (Fin 2)) ≤ 1.368

theorem scalarDenom_pos (ρ : ℝ) :
    ∀ᵐ z ∂law (Fin 2), 0 < scalarDenom (scaledPair ρ z) := by
  suffices h : ∀ᵐ z ∂law (Fin 2), 1 + (ρ : ℂ) * coordinate 0 z ≠ 0 by
    filter_upwards [h] with z hz
    exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg _)
  by_cases hρ : (ρ : ℂ) = 0
  · simp [hρ]
  by_cases hd : ∃ d : Sample (Fin 2), coordinate 0 d ≠ 0
  · obtain ⟨d, hd⟩ := hd
    have h := gaussian_partial_multilinear_nonzero
      (fun _ _ : Unit ↦ (0 : Fin 2)) d 1 ρ hρ Finset.univ (by simpa using hd)
    have he := (measurePreserving_funUnique (law (Fin 2)) Unit).symm
      (MeasurableEquiv.funUnique Unit (Sample (Fin 2)))
    filter_upwards [he.quasiMeasurePreserving.ae h] with z hz
    simpa using hz
  · push Not at hd
    simp [hd]

def projectedPair (c : TorusLegs (Fin 2) → ℂ) (y : Sample Site) : ℂ × ℂ :=
  let g := fun s ↦ ∑ j, c j * coordinate (s, j) y
  ((g 0 + g 1) / 2, (g 0 - g 1) / 2)

theorem projected_moment (hs : ScalarMoment) (c : TorusLegs (Fin 2) → ℂ) :
    (∀ᵐ y ∂law Site, 0 < scalarDenom (projectedPair c y)) ∧
    Integrable (inversePower ∘ projectedPair c) (law Site) ∧
    (∫ y, inversePower (projectedPair c y) ∂law Site) ≤ 1.368 := by
  obtain ⟨ρ, hr, he⟩ := rotatedProjection_law c
  change (law Site).map (projectedPair c) = (law (Fin 2)).map (scaledPair ρ) at he
  have hp : Measurable (projectedPair c) := by
    unfold projectedPair
    simp only [coordinate_apply]
    fun_prop
  have hz : Measurable (scaledPair ρ) := by
    unfold scaledPair
    simp only [coordinate_apply]
    fun_prop
  have hd : Measurable scalarDenom := by unfold scalarDenom; fun_prop
  have hi : Measurable inversePower := (measurable_const.div hd).pow_const _
  have hm : MeasurePreserving (projectedPair c) (law Site) ((law (Fin 2)).map (scaledPair ρ)) :=
    ⟨hp, he⟩
  obtain ⟨hint, hle⟩ := hs ρ hr
  have hpos : ∀ᵐ p ∂(law (Fin 2)).map (scaledPair ρ), 0 < scalarDenom p :=
    (ae_map_iff hz.aemeasurable (measurableSet_lt measurable_const hd)).mpr (scalarDenom_pos ρ)
  refine ⟨hm.quasiMeasurePreserving.ae hpos,
    (hm.integrable_comp hi.aestronglyMeasurable).mpr ?_, ?_⟩
  · exact (integrable_map_measure hi.aestronglyMeasurable hz.aemeasurable).mpr hint
  · rw [← integral_map hp.aemeasurable hi.aestronglyMeasurable, he,
      integral_map hz.aemeasurable hi.aestronglyMeasurable]
    exact hle

variable {L : ℕ} [NeZero L] {μ : ℂ} {σ : ℝ}

/-- Single-site estimate with no restriction on the exterior coefficients. -/
theorem singleDeletion_of_scalar (hs : ScalarMoment) (hμ : μ ≠ 0) :
    SingleDeletion L μ σ := by
  intro A v hv x hx
  obtain ⟨c, hc⟩ := native_projection hμ σ A v hv x hx
  obtain ⟨hpos, hi, he⟩ := projected_moment hs c
  let g := fun y : Sample Site ↦ deletionPower μ σ A (insert v A) (Function.update x v y)
  have hg : Measurable g :=
    (measurable_deletionPower μ σ A (insert v A)).comp (by fun_prop)
  have hle : g ≤ᵐ[law Site] inversePower ∘ projectedPair c := by
    filter_upwards [hpos] with y hy
    have h := hc y
    rw [paired_projection_split, mul_left_comm] at h
    have h' : meanBackground μ σ x A * scalarDenom (projectedPair c y) ≤
        meanBackground μ σ (Function.update x v y) (insert v A) :=
      (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp h
    have hd := (mul_pos hx hy).trans_le h'
    simp only [g, deletionPower, meanBackground_update μ σ x A v hv, Function.comp_apply,
      inversePower]
    apply Real.rpow_le_rpow (div_nonneg hx.le hd.le) _ (by norm_num)
    rw [div_le_div_iff₀ hd hy, one_mul]
    exact h'
  have hint : Integrable g (law Site) := hi.mono' hg.aestronglyMeasurable (by
    filter_upwards [hle] with y hy
    rwa [Real.norm_of_nonneg (show 0 ≤ g y from deletionPower_nonneg ..)])
  exact ⟨hint, (integral_mono_ae hint hi hle).trans he⟩

theorem deletionMoment_of_scalar (hs : ScalarMoment) (hμ : μ ≠ 0) (hσ : 0 < σ) :
    DeletionMoment (nativeTorusLaw L 2 2) (meanBackground μ σ) :=
  deletionMoment_of_single hμ hσ (singleDeletion_of_scalar hs hμ)

end PEPSProofs.BiasConstant

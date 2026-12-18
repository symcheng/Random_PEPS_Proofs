import PEPSProofs.LowCornerPurityTransport
import PEPSProofs.LowCornerMixedHaar

/-! Native spectator readouts and their equivalence with the numbered
product Haar readout, with any bond dimension and Born history. -/

open Matrix MeasureTheory PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (Direction)
open FrontierParseval (readRight)
open FrontierHaar (boundaryHaar)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
  (U U' : SpectProfile c x)

open scoped Classical

theorem measurable_mixed_born :
    Measurable (fun p : SpectRotation c x H D p × gaussianGraphSamples G D p ↦
      checkerboardMixedRotatedChildBornMarginal c x hx H h p.1 p.2 U) := by
  have hM := (measurable_pi_apply U).comp (measurable_snd.comp
    (measurable_checkerboardMixedRotatedCavityArrays (D := D) c x hx H h))
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [checkerboardMixedRotatedChildBornMarginal, checkerboardChildMarginal,
    partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hM)

theorem measurable_mixed_reference :
    Measurable (fun p : SpectRotation c x H D p × gaussianGraphSamples G D p ↦
      checkerboardMixedRotatedReferenceMarginal c x hx H h p.1 p.2 U) := by
  have hM := (measurable_pi_apply U).comp (measurable_fst.comp
    (measurable_checkerboardMixedRotatedCavityArrays (D := D) c x hx H h))
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [checkerboardMixedRotatedReferenceMarginal, checkerboardChildMarginal,
    partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hM)

private theorem measurable_readout_sq {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {A B : Ω → Matrix (I × J) (I × J) ℂ} (hA : Measurable A) (hB : Measurable B)
    (F : Matrix J J ℂ) :
    Measurable fun p ↦ frobeniusNormSq (readRight (A p - B p) F) := by
  simp only [frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum, FrontierParseval.readRight_apply,
    Matrix.sub_apply]
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun l _ ↦ ?_
  refine Measurable.pow_const (Measurable.norm ?_) _
  refine Finset.measurable_fun_sum _ fun r _ ↦ Finset.measurable_fun_sum _ fun s _ ↦ ?_
  have hm {C : Ω → Matrix (I × J) (I × J) ℂ} (hc : Measurable C) :
      Measurable fun p ↦ C p (i, r) (l, s) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hc)
  exact ((hm hA).sub (hm hB)).mul_const _

def nativeEnergy (Q : SpectRotation c x H D p) (z : gaussianGraphSamples G D p) : ℝ :=
  let A := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z
  ∑ j : c.OtherSelectedEdge x → Direction D,
    frobeniusNormSq (readRight (A U - A U') (indexedObservable j))

theorem measurable_nativeEnergy :
    Measurable (Function.uncurry (nativeEnergy (D := D) c x hx H h U U')) := by
  unfold Function.uncurry nativeEnergy
  exact Finset.measurable_fun_sum _ fun j _ ↦
    measurable_readout_sq (measurable_mixed_born c x hx H h U)
      (measurable_mixed_born c x hx H h U') _

theorem nativeEnergy_integral [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (z : gaussianGraphSamples G D p) :
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : Finset V) := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S h hD hp
    (∫ Q, nativeEnergy c x hx H h U U' Q z ∂checkerboardMixedSpectatorHaarLaw c x H D p) =
      ∫ W, spectatorEnergy es (B U.val - B U'.val) W ∂boundaryHaar es := by
  intro es B
  let ν := checkerboardMixedSpectatorHaarLaw c x H D p
  let num := checkerboardBoundarySampleInv es ∘ checkerboardMixedHaarNumbering c x H hD hp
  let E := spectatorEnergy es (B U.val - B U'.val)
  have he : (fun Q ↦ nativeEnergy c x hx H h U U' Q z) = E ∘ num := by
    funext Q
    refine Fintype.sum_equiv (checkerboardMixedWickDirection c x hx H hD hp) _ _ fun j ↦ ?_
    rw [checkerboardMixedRotatedBorn_readRight_difference c x hx H h hD hp Q z U U' j]
    rfl
  have hm : MeasurePreserving num ν (boundaryHaar es) :=
    checkerboardMixedHaarAdjointNumbering_measurePreserving c x H hD hp
  have hi : Integrable E (boundaryHaar es) := checkerboardSpectator_energy_integrable es _
  have ht : AEStronglyMeasurable E (Measure.map num ν) := hm.map_eq.symm ▸ hi.aestronglyMeasurable
  have hu := integral_map hm.aemeasurable ht
  rw [hm.map_eq] at hu
  rw [he]
  exact hu.symm

/-- A measurable family of scalar costs may be averaged by changing
the Gaussian rows separately for each fixed spectator rotation. -/
theorem transported_average {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure K) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : K → Ω → ℝ} (hf : Integrable f μ)
    (hm : Measurable (Function.uncurry g))
    (hr : ∀ u, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ g u = f ∘ R) :
    Integrable (fun z ↦ ∫ u, g u z ∂ν) μ ∧
    (∫ z, ∫ u, g u z ∂ν ∂μ) = ∫ z, f z ∂μ := by
  have ht (u) : Integrable (g u) μ ∧ (∫ z, ‖g u z‖ ∂μ) = (∫ z, ‖f z‖ ∂μ) ∧
      (∫ z, g u z ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, he⟩ := hr u
    rw [he]
    have eq {a : Ω → ℝ} (hi : Integrable a μ) : (∫ z, a (R z) ∂μ) = ∫ z, a z ∂μ := by
      have ha : AEStronglyMeasurable a (Measure.map R μ) := hR.map_eq.symm ▸ hi.aestronglyMeasurable
      rw [← integral_map hR.aemeasurable ha, hR.map_eq]
    exact ⟨hR.integrable_comp_of_integrable hf, eq hf.norm, eq hf⟩
  have hg : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦ (ht u).1, ?_⟩
    simp only [Function.uncurry_apply_pair, (ht _).2.1]
    exact integrable_const _
  refine ⟨hg.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hg]
  simp_rw [(ht _).2.2]
  simp

end PEPSProofs.LowCorner

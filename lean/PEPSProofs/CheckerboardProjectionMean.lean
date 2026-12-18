import PEPSProofs.CheckerboardRootProjections
import PEPSProofs.CheckerboardRootHaarSpectatorIntegrability

/-! Integrability and normalization of the actual error used in the
signed deletion identity, for every sharp history. -/

open MeasureTheory Matrix
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn
open FrontierFive (Cut)

variable {D p : ℕ} [NeZero p]

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem checkerboard_matrix_difference {I Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Matrix I I ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z ↦ f z - g z) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have entry {u : Ω → Matrix I I ℂ} (hu : Measurable u) : Measurable (fun z ↦ u z i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hu)
  exact (entry hf).sub (entry hg)

theorem checkerboard_observed_integrable (hD : D ≠ 0) (c : Cut G) (H : Finset V)
    (h : H → Fin p) (B U : Finset V) :
    Integrable (fun z ↦ c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U)
      (gaussianGraphLaw G D p) := by
  let A (z : gaussianGraphSamples G D p) := bornDefectRows (gaussianGraphRows z) H h
  let T (W : Finset V) z := c.selectedState (A z) W
  let F := fun X : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ ↦
    ∑ j, ‖(X * c.selectedProduct j).trace‖ ^ 2
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2
  have hm (W : Finset V) : Measurable (T W) := measurable_bornDefect_selectedState c H W h
  have hp (W : Finset V) : ∀ᵐ z ∂gaussianGraphLaw G D p,
      (T W z).PosSemidef ∧ (T W z).trace = 1 := by
    filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) hD (NeZero.ne p) H h] with z hz
    exact ⟨c.selectedState_posSemidef _ _, c.selectedState_trace _ _
      (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ W (hz W) c)⟩
  have hdiff := checkerboard_matrix_difference (hm U) (hm B)
  exact integrable_continuous_density_sub F hF (T B) (T U) hdiff (hp B) (hp U)

theorem checkerboard_tilted_observed_integrable (hD : D ≠ 0) (hp : 1 < p)
    (c : Cut G) (H : Finset V) (h : H → Fin p) (B U : Finset V) :
    Integrable (fun z ↦ bornTiltWeight (gaussianGraphRows z) H (U \ c.removed) h *
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U) (gaussianGraphLaw G D p) := by
  have hi := checkerboard_observed_integrable hD c H h B U
  apply hi.bdd_mul (measurable_gaussianGraph_bornTiltWeight H (U \ c.removed) h).aestronglyMeasurable
    (c := (p : ℝ) ^ H.card)
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (bornTiltWeight_nonneg _ _ _ _)]
  exact bornTiltWeight_le_history_count _ _ _ _ (hz _)

/-- The left side of gaussianCheckerboard_signedDeletion_mean, with the
uniform history count divided out. This definition applies to every cut. -/
def checkerboardCutMean (D : ℕ) (c : Cut G) (H U B : Finset V) (p : ℕ) :=
  (∑ h : H → Fin p, ∫ z, bornTiltWeight (gaussianGraphRows z) H (U \ c.removed) h *
    c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U ∂gaussianGraphLaw G D p) /
      (p : ℝ) ^ H.card

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem checkerboardProjectedError_integral (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset TV) (v : TV) (M : Finset TV) (c : Cut (TG)) (hc : c.removed = {v}) :
    let μ := gaussianGraphLaw (TG) D p
    let F := fun z ↦ checkerboardProjectedError (gaussianGraphRows z) H v M c
    Integrable F μ ∧ (∫ z, F z ∂μ) = checkerboardCutMean D c H Finset.univ M p := by
  intro μ F
  let f (h : H → Fin p) (z : gaussianGraphSamples (TG) D p) :=
    bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ c.removed) h *
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) M Finset.univ
  have hi (h : H → Fin p) : Integrable (f h) μ :=
    checkerboard_tilted_observed_integrable hD hp c H h M Finset.univ
  have he : F = fun z ↦ (∑ h, f h z) / (p : ℝ) ^ H.card := by
    funext z
    have hs : Finset.univ \ c.removed = Finset.univ.erase v := by
      ext x
      simp [hc]
    simp only [F, checkerboardProjectedError, bornHistoryMass, f, hs,
      div_mul_eq_mul_div, Finset.sum_div]
  rw [he, integral_div, integral_finsetSum _ (fun h _ ↦ hi h)]
  exact ⟨(integrable_finsetSum _ (fun h _ ↦ hi h)).div_const _, rfl⟩

variable [Fact (2 < L)]

/-- It remains to prove a numerical upper bound on the actual projected
means. Integrability and the conversion to the physical output law are proved. -/
theorem checkerboard_joint_of_cut_mean (hD : 2 ≤ D) (hp : 1 < p)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    (h : ∀ r, checkerboardUseBall L r →
      ∀ (H : Finset TV) (v : TV), (↑H : Set TV) ⊆ color → v ∈ color → v ∉ H →
      ∀ c : Cut (TG), c.removed = {v} → c.selected.Nonempty →
        checkerboardCutMean D c H Finset.univ (checkerboardBallMask v r) p ≤ C * Real.exp (-β) ^ r) :
    CheckerboardJointGuarantee L D p color
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 + (D : ℝ) ^ 4 * (15 * C)) (β / 4) := by
  let : NeZero D := ⟨by omega⟩
  apply checkerboard_joint_of_projections hD hp hC hβ
  intro r hr H v hH hv hfresh c hc hne
  obtain ⟨hi, he⟩ := checkerboardProjectedError_integral (NeZero.ne D) hp H v
    (checkerboardBallMask v r) c hc
  exact ⟨hi, he.le.trans (h r hr H v hH hv hfresh c hc hne)⟩

end PEPSProofs.ReadoutBorn

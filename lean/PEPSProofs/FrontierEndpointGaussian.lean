import PEPSProofs.FrontierAugmentedCut
import PEPSProofs.FrontierCutLaw

/-! Conjugation and regrouping of the actual Gaussian rows at a cut endpoint. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexConjugate

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev EndpointRows (c : Cut G) (v : c.Remaining) (D p : ℕ) := Fin p × (c.ExposedAt v → Fin D)
abbrev EndpointColumns (c : Cut G) (v : c.Remaining) (D : ℕ) := c.ContractedAt v → Fin D

instance (c : Cut G) (v : c.Remaining) : Fintype (c.EndpointRows v D p) := by
  classical
  exact instFintypeProd _ _
instance (c : Cut G) (v : c.Remaining) : Fintype (c.EndpointColumns v D) := by
  classical
  exact Pi.instFintype
instance (c : Cut G) (v : c.Remaining) : Fintype (c.EndpointRows v D p × c.EndpointColumns v D) :=
  instFintypeProd _ _

/-- The finite renumbering from graph sampling indices to endpoint row and input. -/
def endpointSampleIndex (c : Cut G) (v : c.Remaining) :
    (Fin p × Fin (Fintype.card (SiteIndex G D v.val))) ≃
      c.EndpointRows v D p × c.EndpointColumns v D :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _).symm).trans (c.endpointMatrixIndex v)

private def conjugateSample (ι : Type*) [Fintype ι] : Sample ι ≃ₗᵢ[ℝ] Sample ι :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : ι × Fin 2 ↦
    if j.2 = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

/-- The conjugation required by the cavity Gram convention is orthogonal on
the real coordinates of the site sample. -/
def endpointSampleIsometry (c : Cut G) (v : c.Remaining) :
    gaussianGraphSiteSample G D p v.val ≃ₗᵢ[ℝ] Sample (c.EndpointRows v D p × c.EndpointColumns v D) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr (c.endpointSampleIndex v) (Equiv.refl (Fin 2)))).trans (conjugateSample _)

private theorem endpointSampleIsometry_real (c : Cut G) (v : c.Remaining)
    (y : gaussianGraphSiteSample G D p v.val) (k : c.EndpointRows v D p × c.EndpointColumns v D)
    (j : Fin 2) :
    c.endpointSampleIsometry v y (k, j) =
      if j = 0 then y ((c.endpointSampleIndex v).symm k, j) else -y ((c.endpointSampleIndex v).symm k, j) := by
  unfold endpointSampleIsometry conjugateSample
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp]
  by_cases hj : j = 0 <;> simp [hj, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

theorem endpointSample_coordinate (c : Cut G) (v : c.Remaining)
    (y : gaussianGraphSiteSample G D p v.val) (k : c.EndpointRows v D p × c.EndpointColumns v D) :
    coordinate k (c.endpointSampleIsometry v y) =
      conj (coordinate ((c.endpointSampleIndex v).symm k) y) := by
  rw [coordinate_apply, coordinate_apply]
  simp only [endpointSampleIsometry_real, ite_true, one_ne_zero, ite_false,
    Complex.ofReal_neg, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Regrouping and conjugating the actual site array preserves the standard
complex Gaussian law, including independence of all grouped matrix entries. -/
theorem endpointSample_measurePreserving (c : Cut G) (v : c.Remaining) :
    MeasurePreserving (c.endpointSampleIsometry (D := D) (p := p) v)
      (gaussianGraphSiteLaw G D p v.val) (law (c.EndpointRows v D p × c.EndpointColumns v D)) :=
  ⟨(c.endpointSampleIsometry v).continuous.measurable, stdGaussian_map (c.endpointSampleIsometry v)⟩

/-- Under the original graph law, the grouped endpoint matrix remains
independent of every other site. -/
theorem endpointSample_independent (c : Cut G) (v : c.Remaining) :
    MeasurePreserving
      (fun z : gaussianGraphSamples G D p ↦
        ((gaussianGraphSplit G D p v.val z).1, c.endpointSampleIsometry v (z v.val)))
      (gaussianGraphLaw G D p)
      ((gaussianGraphOutsideLaw G D p v.val).prod (law (c.EndpointRows v D p × c.EndpointColumns v D))) := by
  have h := (MeasurePreserving.id (gaussianGraphOutsideLaw G D p v.val)).prod
    (c.endpointSample_measurePreserving (D := D) (p := p) v)
  exact h.comp (gaussianGraphSplit_measurePreserving v.val)

end

end PEPSProofs.FrontierFive.Cut

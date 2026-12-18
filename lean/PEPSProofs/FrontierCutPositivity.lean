import PEPSProofs.FrontierGraphDeletion
import PEPSProofs.GraphGaussian
import Mathlib.Analysis.Matrix.PosDef

/-! The Gaussian cut normalizers are nonzero almost surely. -/

open ManyBody (Edge)
open MeasureTheory
open scoped Matrix BigOperators

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- When no tensors are removed, the trace of the cut Gram is the whole
double contraction. -/
theorem cutGram_trace_empty (c : Cut G) (h : c.removed = ∅)
    (A : SiteRows G D p) (U : Finset V) :
    (c.cutGram A U).trace = doubleContraction (activityOperators A U) := by
  classical
  let _ : IsEmpty c.BoundaryEdge := ⟨fun e ↦ by simpa [IsBoundary, h] using e.property⟩
  let _ : Unique (c.BoundaryEdge → Fin D) :=
    ⟨⟨fun e ↦ isEmptyElim e⟩, fun _ ↦ funext fun e ↦ isEmptyElim e⟩
  let eI : c.InternalEdge ≃ Edge G :=
    Equiv.subtypeUnivEquiv fun e ↦ by simp [IsInternal, h]
  let eV : c.Remaining ≃ V := Equiv.subtypeUnivEquiv fun v ↦ by simp [h]
  let e := Equiv.arrowCongr eI.symm (Equiv.refl (Fin D))
  have hsite (η : Edge G → Fin D) (b : c.BoundaryEdge → Fin D) (v : c.Remaining) :
      c.cutAtSite v (e η) b = atSite v.val η := by
    funext q
    have hi : c.IsInternal q.val := by simp [IsInternal, h]
    rw [cutAtSite, dite_eq_left hi]
    rfl
  have hsum (f : (c.InternalEdge → Fin D) → ℂ) : (∑ η, f η) = ∑ η, f (e η) :=
    (e.sum_comp f).symm
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique, cutGram_apply]
  unfold doubleContraction
  rw [hsum]
  simp_rw [hsum, hsite]
  refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
  exact eV.prod_comp fun v ↦ activityOperators A U v (atSite v ket) (atSite v bra)

/-- A nonzero full contraction forces the normalizer of every cut to be nonzero.
Otherwise the positive semidefinite Gram is zero and remains zero on every
insertion back to the full graph. -/
theorem cutGram_trace_ne_zero_of_partialContraction_pos (A : SiteRows G D p) (U : Finset V)
    (h : 0 < partialContraction A U) (c : Cut G) : (c.cutGram A U).trace ≠ 0 := by
  have hfull : doubleContraction (activityOperators A U) ≠ 0 := by
    intro hz
    rw [partialContraction, hz, Complex.zero_re, zero_div] at h
    exact (lt_irrefl _ h)
  have hcut (H : Finset V) : ∀ d : Cut G, d.removed = H → (d.cutGram A U).trace ≠ 0 := by
    induction H using Finset.induction_on with
    | empty =>
        intro d hd
        simpa only [d.cutGram_trace_empty hd A U] using hfull
    | insert x H hx ih =>
        intro d hd hzero
        let parent : Cut G := ⟨H, ∅, by simp⟩
        have hparent := ih parent rfl
        have hchild := (d.cutGram_posSemidef A U).trace_eq_zero_iff.mp hzero
        rw [parent.cutGram_glue d x hx hd, hchild] at hparent
        have hglue : parent.glueKernel d x hx hd (activityOperators A U x) 0 = 0 := by
          ext b b'
          simp [glueKernel]
        rw [hglue, Matrix.trace_zero] at hparent
        exact hparent rfl
  exact hcut c.removed c rfl

/-- Under the original independent Gaussian law, the actual cut normalizer is
nonzero for all cuts and all activity profiles almost surely. -/
theorem gaussianCut_trace_ne_zero_ae (hD : D ≠ 0) (hp : 1 < p) :
    ∀ᵐ x ∂gaussianGraphLaw G D p, ∀ c : Cut G, ∀ U : Finset V,
      (c.cutGram (gaussianGraphRows x) U).trace ≠ 0 := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx c U
  exact cutGram_trace_ne_zero_of_partialContraction_pos (gaussianGraphRows x) U (hx U) c

end

end PEPSProofs.FrontierFive.Cut

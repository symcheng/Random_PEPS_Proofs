import PEPSProofs.ReadoutSeedCutAmplitude

/-! The numerator of the native seed deletion ratio is the squared norm of
the exterior and seed amplitudes joined along their shared cut. -/

open ManyBody (Edge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

theorem seedCut_partialContraction_amplitude (A : SiteRows G D p) (U S : Finset V) :
    partialContraction A U =
      (∑ σ : (v : V) → Fin p ⊕ SiteIndex G D v, Complex.normSq
        (∑ b : (seedCut (G := G) S).BoundaryEdge → Fin D,
          (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
            (seedCut (G := G) S).cutAmplitude A U (fun v ↦ σ v.val) b)) /
        (D : ℝ) ^ Fintype.card (Edge G) := by
  classical
  let rows (v : V) := (Finset.univ : Finset (Fin p ⊕ SiteIndex G D v))
  have h := finite_double_layer_summation (K := Edge G → Fin D) rows
    (fun v s η ↦ partialAmplitude A U v s (atSite v η))
  have hex : (((∑ σ : (v : V) → Fin p ⊕ SiteIndex G D v, Complex.normSq
      (∑ η : Edge G → Fin D, ∏ v : V, partialAmplitude A U v (σ v) (atSite v η))) : ℝ) : ℂ) =
      doubleContraction (activityOperators A U) := by
    simp only [rows, Fintype.piFinset_univ] at h
    rw [h]
    unfold doubleContraction
    refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simpa only [rows, Complex.star_def] using partialAmplitude_gram A U v (atSite v ket) (atSite v bra)
  rw [partialContraction, ← hex, Complex.ofReal_re]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ congrArg Complex.normSq (seedCut_amplitude_glue A U S σ)

end PEPSProofs.ReadoutBorn

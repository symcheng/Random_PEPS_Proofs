import PEPSProofs.BiasConstantArithmetic
import PEPSProofs.BiasConstantBackground
import PEPSProofs.BiasConstantFactor
import PEPSProofs.BiasConstantFractional
import PEPSProofs.BiasConstantMarked

/-! Reduction of `bias:prop:partialsix` on the original Gaussian sample space
to inverse moments, second moments of connected activities and a contour sum.
Those estimates are hypotheses in this file. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The two normalizations agree even when the contraction vanishes. -/
theorem normalized_eq_productF (A : NativeTorusRows L 2 2) :
    normalized A = productF (nativeRowsToSquare A) := by
  funext U
  have h : nativeRowsToSquare (fill A U) = fillRows (nativeRowsToSquare A) U := by
    funext v s i
    simp [fill, fillRows]
  rw [normalized, ← graphSquaredNorm_nativeRowsToSquare, h,
    ← torusFullWeight_eq_graphSquaredNorm _ (by decide) (by decide),
    torusFullWeight, partial_fillRows, torusWeightScale, squareTorus_edge_card,
    Nat.cast_ofNat, ← mul_assoc, pow_mul (2 : ℝ) 2, ← mul_pow, ← mul_pow]
  norm_num

theorem meanBackground_separated (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (S T : Finset (TorusVertex L L)) (hd : Disjoint S T)
    (hs : ∀ v ∈ S, ∀ w ∈ T, ¬(torusGraph L L).Adj v w) :
    meanBackground μ σ x (S ∪ T) = meanBackground μ σ x S * meanBackground μ σ x T := by
  unfold meanBackground
  rw [normalized_eq_productF, productF_union_separated _ (by decide) S T hd hs,
    Finset.card_union_of_disjoint hd, pow_add, div_mul_div_comm]

/-- Second-moment input for a component with holes v and w. The bound
depends on the whole component, including both holes. -/
def ConnectedMoments (μ : ℂ) (σ : ℝ) (a : Finset (TorusVertex L L) → ℝ) : Prop :=
  ∀ (B : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ B → w ∉ B →
    let K := insert v (insert w B)
    (torusGraph L L).induce (K : Set (TorusVertex L L)) |>.Connected →
      0 ≤ a K ∧ Integrable (fun x ↦ |activity (meanBackground μ σ x) v w B| ^ 2)
        (nativeTorusLaw L 2 2) ∧
      (∫ x, |activity (meanBackground μ σ x) v w B| ^ 2 ∂nativeTorusLaw L 2 2) ≤ a K ^ 2

/-- The deterministic contour estimate, with the factor from both
directions of the cross-ratio included in the constant. -/
def ContourSum (a : Finset (TorusVertex L L) → ℝ) (C : ℕ) : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
    2 * (∑ B ∈ connectedSupports (torusGraph L L) U v w,
      componentCost B.card (a (insert v (insert w B)))) / (6 / 11 : ℝ) ≤
        C * (499 / 500 : ℝ) ^ (torusGraph L L).dist v w

/-- The connected expansion of the actual mean-normalized contractions. -/
theorem meanBackground_gap (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) :
    gap (meanBackground μ σ x) U v w =
      ∑ B ∈ connectedSupports (torusGraph L L) U v w,
        activity (meanBackground μ σ x) v w B / 2 * meanBackground μ σ x (U \ B) ^ 2 := by
  exact marked_identity_connected _ (meanBackground_empty μ σ x) _
    (meanBackground_separated μ σ x) U v w

/-- Given the two moment estimates and the weighted count, the
absolute log cross-ratio of the parameter-free estimator is integrable
and has the required exponential decay under the original law. -/
theorem logDecay_of_moments {μ : ℂ} {σ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ)
    {a : Finset (TorusVertex L L) → ℝ} {C : ℕ}
    (hd : DeletionMoment (nativeTorusLaw L 2 2) (meanBackground μ σ))
    (hm : ConnectedMoments μ σ a) (hc : ContourSum a C) :
    LogDecay (nativeTorusLaw L 2 2) (fun x ↦ normalized (sampleRows μ σ x)) C := by
  intro U v w hvw hv hw
  let S := connectedSupports (torusGraph L L) U v w
  let T := fun B (x : nativeTorusSamples L 2 2) ↦ activity (meanBackground μ σ x) v w B
  have hs (B) (hB : B ∈ S) : B ⊆ U := (mem_connectedSupports.mp hB).1
  have hl := two_hole_log (meanBackground μ σ) (meanBackground_ae_pos hμ hσ)
    (measurable_meanBackground μ σ) hd U v w hvw hv hw S hs T
    (fun B ↦ a (insert v (insert w B)))
    (fun B hB ↦ hm B v w hvw (Finset.notMem_mono (hs B hB) hv)
      (Finset.notMem_mono (hs B hB) hw) (mem_connectedSupports.mp hB).2)
    (fun x ↦ meanBackground_gap μ σ x U v w)
  simp only [meanBackground_crossRatio hμ σ _ U v w hvw hv hw] at hl
  exact ⟨hl.1, hl.2.trans (hc U v w hvw hv hw)⟩

end PEPSProofs.BiasConstant

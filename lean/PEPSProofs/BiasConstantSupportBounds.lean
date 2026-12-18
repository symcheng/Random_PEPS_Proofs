import PEPSProofs.BiasConstantAlgorithm
import PEPSProofs.BiasConstantConnectedCount
import PEPSProofs.BiasConstantContour

/-! From the two estimates in the proof of `bias:prop:partialsix` to
the fixed-bias algorithm. Both estimates remain hypotheses here. -/

open MeasureTheory PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The bound after summing the spins along a spanning tree, before
counting the connected spanning edge sets. -/
def wickBound (D : ℝ) (K : Finset (TorusVertex L L)) : ℝ :=
  D * (1.056 / 1152 : ℝ) ^ K.card *
    (spanningSets ((torusGraph L L).induce (K : Set (TorusVertex L L)))).card

theorem wickBound_le_sq {D : ℝ} (hD : 0 < D) (K : Finset (TorusVertex L L)) :
    wickBound D K ≤ envelope D K ^ 2 := by
  have hb : 0 < secondBase := by unfold secondBase; norm_num
  rw [wickBound, envelope, activityBound, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (spanningSets_le K) (by positivity)).trans_eq ?_
  rw [show secondBase = 1.056 / 1152 * (25 / 4) by unfold secondBase; norm_num, mul_pow]
  ring

/-- The analytic input at κ ≥ 6. The constant D absorbs the root cost
and is independent of the variance, mean, period, and holes. -/
def WickEstimate (D : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
    ∀ (μ : ℂ) (σ : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
      ∀ (B : Finset (TorusVertex m m)) (v w : TorusVertex m m), v ≠ w → v ∉ B → w ∉ B →
        let K := insert v (insert w B)
        let term := fun x ↦ |activity (meanBackground μ σ x) v w B| ^ 2
        ((torusGraph m m).induce (K : Set (TorusVertex m m))).Connected →
          Integrable term (nativeTorusLaw m 2 2) ∧
            (∫ x, term x ∂nativeTorusLaw m 2 2) ≤ wickBound D K

theorem support_bounds_of_wick_and_size {D : ℝ} (hD : 0 < D)
    (hw : WickEstimate D) (hs : SizeEstimate) :
    ∃ C : ℕ, 0 < C ∧ UniformSupportBounds C := by
  obtain ⟨C, hc, hc'⟩ := contour_of_sizeEstimate hs hD
  refine ⟨C, hc, ?_⟩
  intro m _ _ hm μ σ hσ hκ
  let _ : Fact (2 < m) := ⟨by omega⟩
  refine ⟨envelope D, ?_, hc' m hm⟩
  intro B v w hvw hv hw' K hk
  obtain ⟨hi, he⟩ := hw m hm μ σ hσ hκ B v w hvw hv hw' hk
  exact ⟨Real.sqrt_nonneg _, hi, he.trans (wickBound_le_sq hD K)⟩

/-- Conditional form of `bias:thm:constant`. The integer C and the
exponent of the arithmetic bound are uniform over the entire family. -/
theorem fixed_bias_of_wick_and_size {D : ℝ} (hD : 0 < D)
    (hw : WickEstimate D) (hs : SizeEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  obtain ⟨C, hc, hb⟩ := support_bounds_of_wick_and_size hD hw hs
  refine ⟨C, hc, ?_⟩
  intro m hm
  let _ : NeZero m := ⟨by omega⟩
  let _ : Fact (1 < m) := ⟨by omega⟩
  let _ : Fact (2 < m) := ⟨by omega⟩
  intro μ σ ε η hσ hκ hε hε' hη hη'
  exact fixed_bias_of_support_bounds hc hb hm μ σ hσ hκ hε hε' hη hη'

end PEPSProofs.BiasConstant

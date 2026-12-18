import PEPSProofs.TorusContourLow
import PEPSProofs.TorusContourHigh

/-! End-to-end form of the relative norm approximation theorem
`fd:thm:toruscontours` in `arxiv_submission/upload/main.tex`. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.FrontierFive

/-- The two response moments at rate `ρ`. The bound uses the actual
cross-ratio of four contractions of the same Gaussian input. -/
def TorusContourResponse (D : ℕ) (C ρ : ℝ) : Prop :=
  ∀ (L : ℕ) (_hL : 3 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
      let G := torusGraph L L
      let μ := gaussianGraphLaw G D 2
      let Q := gaussianGraphCrossRatio (G := G) (D := D) (p := 2) U v w
      max (∫ x, |Q x - 1| ^ (999 / 1000 : ℝ) ∂μ) (∫ x, |Real.log (Q x)| ∂μ) ≤
        C * ρ ^ G.dist v w

/-- Relative norm approximation and both response bounds on the square torus.
Each response constant is uniform over its full bond-dimension range. -/
theorem torusContours :
    (∀ D : ℕ, 5 ≤ D → TorusContourRelativeNorm D) ∧
    (∀ ρ : ℝ, 991 / 1000 < ρ → ρ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 5 ≤ D → D ≤ 12 → TorusContourResponse D C ρ) ∧
    (∀ ρ : ℝ, 917 / 1000 < ρ → ρ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 13 ≤ D → TorusContourResponse D C ρ) := by
  refine ⟨torusContour_relativeNorm, ?_, ?_⟩
  · intro ρ hρ _
    refine ⟨2704 + (2704 : ℝ) ^ (999 / 1000 : ℝ), by positivity, ?_⟩
    intro D hD hD₁ L hL
    let _ : NeZero L := ⟨by omega⟩
    let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨by omega⟩
    intro U v w hvw hv hw
    exact torusContour_response_low hD hD₁ hρ U v w hvw hv hw
  · intro ρ hρ _
    refine ⟨64 + (64 : ℝ) ^ (999 / 1000 : ℝ), by positivity, ?_⟩
    intro D hD L hL
    let _ : NeZero L := ⟨by omega⟩
    let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨by omega⟩
    intro U v w hvw hv _
    exact torusContour_response_high hD hρ U v w hvw hv

end PEPSProofs.FrontierFive

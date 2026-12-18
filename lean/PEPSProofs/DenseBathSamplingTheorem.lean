import PEPSProofs.DenseBathFixedProfileTheorem
import PEPSProofs.DenseBathSamplingBasis
import PEPSProofs.DenseBathSamplingError

/-! Dense-bath clause (iii) at the same box threshold as the fixed-profile
theorem. The output mass is the law of the counted execution in the
prescribed physical bases. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV)

variable {D p kBox : ℕ} [NeZero p]

/-- Under the traced-box condition, the actual dense sampler approximates
the full ordered Born marginal in any prescribed measurement bases. -/
theorem denseBath_countedSampler (hp : 1 < p) (hkBox : 0 < kBox)
    (hD : max 64 (11 * kBox) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] {m : ℕ}
          (e : Fin m ↪ TorusVertex L L) (X : Finset (TorusVertex L L)),
        DenseBathTracedBoxCover kBox X → reportedSites e ⊆ X →
        ∀ (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
          {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
          let r := sharpSparseSamplingRadius L p m C (Real.exp (-β)) ε η
          let hr : 0 < r := prefixRadius_pos _ _ _ _ _
          let W (v : TorusVertex L L) := denseBathBasisUnitary (b v)
          let μ := gaussianGraphLaw (torusGraph L L) D p
          μ.real {z | ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
            (countedDenseBathTranscriptMassInBasis W (gaussianGraphRows z) e hr)} ≤ η ∧
          m ≤ L * L ∧
          ∀ (A : SquareTorusRows L D p) u, ((countedDenseBathTranscriptInBasis W A e hr u).run.2.toAdd : ℝ) ≤
            (denseBathBasisRowsCount L D p : ℝ) + denseBathSamplingPolynomial L D p m C β ε η := by
  obtain ⟨C, β, hC, hβ, hErr⟩ := denseBath_orderedWeight_true_history_log_error hp hkBox hD
  have hD₂ : 2 ≤ D := by have := (le_max_left 64 (11 * kBox)).trans hD; omega
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ m e X hBath hSub b ε η hε hε₁ hη hη₁ r hr W μ
  have hBath' := hBath.of_subset hSub
  have hComp := countedDenseBathSampler_of_logErrors e hD₂ hp hC hβ hε hε₁ hη hη₁
    (fun i g a ↦ by
      simpa only [denseBathOrderedWeightHistoryError, denseBathCandidateRows, denseBathOrderedWeight,
        dite_eq_left i.isLt, mul_assoc] using hErr L e hBath' i.isLt g a r)
  have hOutput : DenseBathComputationalOutputSamplingBound (D := D) (p := p) e r hr ε η := hComp.1
  have hBasis := countedDenseBathSampler_orthonormalBasis_transfer_of_output_bound b e hD₂ hr hOutput
  have hSize : m ≤ L * L := by
    simpa only [Fintype.card_fin, TorusVertex, Fintype.card_prod, ZMod.card] using
      Fintype.card_le_of_injective e e.injective
  refine ⟨hBasis.2, hSize, fun A u ↦ ?_⟩
  rw [run_countedDenseBathTranscriptInBasis]
  change ((denseBathBasisRowsCount L D p +
    (countedDenseBathTranscript (basisRows W A) e hr u).run.2.toAdd : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  exact add_le_add_right (hComp.2 (basisRows W A) u) _

end PEPSProofs.ReadoutBorn

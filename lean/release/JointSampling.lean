import ThroughSeven
import PEPSProofs.CircuitRotatedSamplers

/-! `ext:thm:checkerboardsixqubits`. Join both execution certificates
to the quantified paper statement on one radius. The costs include all
seeds, even when an outcome has probability zero. -/

open TNLean.PEPS (TorusVertex torusGraph)
open MeasureTheory

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV)
open Circuit (SamplingEval rows)

/-- The polynomial, radius, two laws and both execution certificates
belong to the same two samplers. The input law is the original law. -/
theorem checkerboard_with_circuits :
    ∀ (D p : ℕ), 6 ≤ D → ∀ hp : 2 ≤ p,
      letI : NeZero p := ⟨by omega⟩
      ∃ H B : ℝ, ∃ d : ℕ, 0 < H ∧ 0 < B ∧
        ∀ (L : ℕ) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2),
          letI : NeZero L := ⟨by omega⟩
          letI : Fact (1 < L) := ⟨by omega⟩
          letI : Fact (2 < L) := ⟨by omega⟩
          ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
            let G := torusGraph L L
            let color := {v | checkerboardSevenBlack he phase v = true}
            let μ := gaussianGraphLaw G D p
            let X := ((L * L : ℕ) : ℝ) / (ε * η)
            ∃ r : ℕ, (r : ℝ) ≤ H * Real.log X ∧
              (∀ m (e : Fin m ↪ TorusVertex L L), (∀ i, e i ∈ color) →
                ∀ b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)),
                let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
                let E (A : SquareTorusRows L D p) := countedCheckerboardTranscriptInBasis b A e r
                SamplingEval (m := m) (p := p) rows id E ∧
                μ.real {z | ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
                  (fun h ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = h})} ≤ η ∧
                ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤ B * X ^ d) ∧
              (∀ m, m ≤ L * L → ∀ Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color,
                let E (A : SquareTorusRows L D p) := Q.countedRun A r
                let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
                SamplingEval (m := m) rows (SequentialSampling.stoppedRecord Q.stop) E ∧
                μ.real {z | ε < finiteTV (checkerboardStoppedBorn Q (gaussianGraphRows z))
                  (fun s ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = s})} ≤ η ∧
                ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤ B * X ^ d) := by
  intro D p hD hp
  let _ : NeZero p := ⟨by omega⟩
  have hD' : D ≠ 0 := by omega
  obtain ⟨H, B, d, hH, hB, h⟩ := checkerboard_joint_paper D p hD hp
  refine ⟨H, B, d, hH, hB, ?_⟩
  intro L hL he phase ε η hε hε' hη hη'
  let _ : NeZero L := ⟨by omega⟩
  let _ : Fact (1 < L) := ⟨by omega⟩
  let _ : Fact (2 < L) := ⟨by omega⟩
  obtain ⟨r, hr, hfixed, hadaptive⟩ := h L hL he phase ε η hε hε' hη hη'
  refine ⟨r, hr, ?_, ?_⟩
  · intro m e hc b
    exact ⟨Circuit.checkerBasisSampler hD' e b r, hfixed m e hc b⟩
  · intro m hm Q
    exact ⟨Circuit.adaptiveSampler Q hD' r, hadaptive m hm Q⟩

end PEPSProofs.ReadoutBorn

#print axioms PEPSProofs.ReadoutBorn.checkerboard_with_circuits

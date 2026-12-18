import PEPSProofs.CheckerboardBallProbability
import PEPSProofs.DenseBathSamplingBasis

/-! The counted checkerboard sampler in fixed projective bases. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV recordMass)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Rotate the stored physical rows once, then run the ball sampler. -/
def countedCheckerboardTranscriptInBasis {m : ℕ}
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (A : SquareTorusRows L D p) (e : Fin m ↪ TorusVertex L L) (r : ℕ)
    (u : Fin m → unitInterval) : Arithmetic (Fin m → Fin p) := do
  let B ← denseBathBasisRowsArithmetic (fun v ↦ denseBathBasisUnitary (b v)) A
  countedCheckerboardTranscript B e r u

theorem run_countedCheckerboardTranscriptInBasis {m : ℕ}
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (A : SquareTorusRows L D p) (e : Fin m ↪ TorusVertex L L) (r : ℕ)
    (u : Fin m → unitInterval) :
    let W := fun v ↦ denseBathBasisUnitary (b v)
    (countedCheckerboardTranscriptInBasis b A e r u).run =
      ((countedCheckerboardTranscript (basisRows W A) e r u).run.1,
        Multiplicative.ofAdd (denseBathBasisRowsCount L D p) *
          (countedCheckerboardTranscript (basisRows W A) e r u).run.2) := by
  intro W
  rw [countedCheckerboardTranscriptInBasis, run_bind, run_denseBathBasisRowsArithmetic]

/-- The computational-basis failure probability transfers to any fixed
projective bases. The extra arithmetic cost is the one-time rotation. -/
theorem countedCheckerboardTranscript_basis_transfer {m : ℕ} {Record : Type*}
    [Fintype Record] [DecidableEq Record]
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (e : Fin m ↪ TorusVertex L L) (f : (Fin m → Fin p) → Record) (r : ℕ)
    {ε η B : ℝ} :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
    let E (A : SquareTorusRows L D p) :=
      ε < finiteTV (recordMass f (sharpOrderedHistoryMass A e))
        (recordMass f fun h ↦ ν.real {u | (countedCheckerboardTranscript A e r u).run.1 = h})
    μ.real {z | E (gaussianGraphRows z)} ≤ η →
    (∀ (A : SquareTorusRows L D p) u, ((countedCheckerboardTranscript A e r u).run.2.toAdd : ℝ) ≤ B) →
    μ.real {z | ε < finiteTV (recordMass f (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e))
      (recordMass f fun h ↦ ν.real
        {u | (countedCheckerboardTranscriptInBasis b (gaussianGraphRows z) e r u).run.1 = h})} ≤ η ∧
    ∀ (A : SquareTorusRows L D p) u,
      ((countedCheckerboardTranscriptInBasis b A e r u).run.2.toAdd : ℝ) ≤
        denseBathBasisRowsCount L D p + B := by
  intro G μ ν E hProb hCost
  let W := fun v ↦ denseBathBasisUnitary (b v)
  have hMap := basisSample_measurePreserving (G := G) (D := D) W
  constructor
  · have hSet :
        {z | ε < finiteTV (recordMass f (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e))
          (recordMass f fun h ↦ ν.real
            {u | (countedCheckerboardTranscriptInBasis b (gaussianGraphRows z) e r u).run.1 = h})} =
          (basisSample (G := G) (D := D) W) ⁻¹' {z | E (gaussianGraphRows z)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, denseBathOrderedBasisHistoryMass_eq,
        run_countedCheckerboardTranscriptInBasis, gaussianGraphRows_basisSample, W]
    rw [hSet, measureReal_def, hMap.measure_preimage_emb
      (basisSample (G := G) (D := D) W).measurableEmbedding, ← measureReal_def]
    exact hProb
  · intro A u
    rw [run_countedCheckerboardTranscriptInBasis]
    change ((denseBathBasisRowsCount L D p +
      (countedCheckerboardTranscript (basisRows W A) e r u).run.2.toAdd : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    exact add_le_add le_rfl (hCost (basisRows W A) u)

end PEPSProofs.ReadoutBorn

import PEPSProofs.CircuitBasis
import PEPSProofs.CircuitSamplers
import PEPSProofs.CheckerboardBallBasis
import PEPSProofs.CheckerboardAdaptiveRun

/-! Sampling in fixed and adaptively selected bases. A fixed rotation
is computed once. Adaptive rotations are charged on every live step. -/

open MeasureTheory
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)

namespace PEPSProofs.Circuit

open ReadoutBorn
open TNLean.PEPS (TorusVertex)
open SequentialSampling (stoppedRecord)

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

theorem denseBasisSampler (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L)
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) {r : ℕ} (hr : 0 < r) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedDenseBathTranscriptInBasis W A e hr) := by
  refine SamplingEval.of_prepared (fun A ↦ denseBathConditionalArithmetic (basisRows W A) e hr)
    (basis W) ?_ (fun A u ↦ run_countedDenseBathTranscriptInBasis W A e hr u)
  intro n hn h
  exact (denseStep hD e hr n hn h).comp (basisRows W) Set.subset_union_right

theorem checkerBasisSampler (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L)
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))) (r : ℕ) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedCheckerboardTranscriptInBasis b A e r) := by
  let W := fun v ↦ denseBathBasisUnitary (b v)
  refine SamplingEval.of_prepared (fun A ↦ checkerboardConditionalArithmetic (basisRows W A) e r)
    (basis W) ?_ (fun A u ↦ run_countedCheckerboardTranscriptInBasis b A e r u)
  intro n hn h
  exact (checkerStep hD e r n hn h).comp (basisRows W) Set.subset_union_right

variable {color : Set (TorusVertex L L)}
  (Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color)

omit [NeZero p] in
/-- A stopped run uses constant dummy probabilities. A live run builds
and pays for the newly prescribed rows before using the ball circuit. -/
theorem adaptiveStep (hD : D ≠ 0) (r n : ℕ) (hn : n < m) (h : Fin n → Fin p) :
    VectorEval (rows (D := D)) (fun A ↦ Q.conditionalArithmetic A r n h) := by
  classical
  by_cases hl : checkerboardProtocolLive Q.stop h
  · let W := fun v ↦ denseBathBasisUnitary (Q.bases hn h hl v)
    have hw := basis (D := D) W
    have hs := checkerStep hD (Q.sites hn h hl) r n (Nat.lt_succ_self n) h
    obtain ⟨k, hk, hb⟩ := hs.comp (basisRows W)
      (Set.subset_union_right (s := rows))
    refine ⟨denseBathBasisRowsCount L D p + k, ?_, ?_⟩
    · intro A
      simp only [CheckerboardAdaptiveProtocol.conditionalArithmetic, dite_eq_left hn,
        dite_eq_left hl, run_bind, run_denseBathBasisRowsArithmetic]
      exact congrArg (denseBathBasisRowsCount L D p + ·) (hk A)
    · simp only [CheckerboardAdaptiveProtocol.conditionalArithmetic, dite_eq_left hn,
        dite_eq_left hl, run_bind, run_denseBathBasisRowsArithmetic]
      exact hw.seq hb
  · simp only [CheckerboardAdaptiveProtocol.conditionalArithmetic, dite_eq_left hn,
      dite_eq_right hl]
    apply VectorEval.of_run (fun _ _ ↦ (p : ℝ)⁻¹) 0 (fun _ ↦ rfl)
    apply (Builds.const (Complex.ofReal ((p : ℝ)⁻¹))).outputs
    rintro _ ⟨a, rfl⟩
    exact rfl

/-- Only outcomes retained by the protocol are returned. The trace
accounts for all comparisons, including those drawing dummy outcomes. -/
theorem adaptiveSampler (hD : D ≠ 0) (r : ℕ) :
    SamplingEval (m := m) (rows (D := D)) (stoppedRecord Q.stop) (fun A ↦ Q.countedRun A r) := by
  apply SamplingEval.of_kernel (fun A ↦ Q.conditionalArithmetic A r)
  · exact adaptiveStep Q hD r
  · intro A u
    rw [CheckerboardAdaptiveProtocol.countedRun, run_bind, run_pure]
    rfl

end PEPSProofs.Circuit

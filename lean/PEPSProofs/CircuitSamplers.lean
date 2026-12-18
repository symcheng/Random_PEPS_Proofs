import PEPSProofs.CircuitConditionals
import PEPSProofs.CircuitSampling
import PEPSProofs.CircuitSmallSampler

/-! Complete transcript circuits. Each claim uses the returned counter of
the named sampler and holds on every seed, including endpoints. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex)
open ReadoutBorn

variable {L D p m : ℕ} [NeZero L] [NeZero p]

/-- Exact labelled contractions also cover periods one and two. -/
theorem smallSampler (hD : D ≠ 0) (hp : 2 ≤ p) (e : Fin m ↪ TorusVertex L L) :
    SamplingEval (p := p) (m := m) (nativeRows (D := D)) id (fun A ↦ countedNativeSmallTorusTranscript A e) := by
  apply SamplingEval.of_kernel (fun A ↦ nativeExactConditionalArithmetic A e)
  · exact smallConditional hD hp e
  · exact fun _ _ ↦ rfl

variable [Fact (1 < L)] [Fact (2 < L)]

theorem sparseSampler (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L) (r : ℕ) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedSharpSparseTranscript A e r) := by
  apply SamplingEval.of_kernel (fun A ↦ orderedSharpSparseConditionalArithmetic A e r)
  · exact sparseStep hD e r
  · exact fun _ _ ↦ rfl

theorem denseSampler (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedDenseBathTranscript A e hr) := by
  apply SamplingEval.of_kernel (fun A ↦ denseBathConditionalArithmetic A e hr)
  · exact denseStep hD e hr
  · exact fun _ _ ↦ rfl

theorem checkerSampler (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L) (r : ℕ) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedCheckerboardTranscript A e r) := by
  apply SamplingEval.of_kernel (fun A ↦ checkerboardConditionalArithmetic A e r)
  · exact checkerStep hD e r
  · exact fun _ _ ↦ rfl

end PEPSProofs.Circuit

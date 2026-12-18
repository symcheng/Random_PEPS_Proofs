import PEPSProofs.CheckerboardBallSampling
import PEPSProofs.CircuitSparse
import PEPSProofs.CircuitVector

/-! Arithmetic circuits for one conditional distribution in
`ext:thm:checkerboardsixqubits`. The order and outcomes so far are fixed.
The circuit covers both the local contraction and the exact fallback. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex)
open ReadoutBorn

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Each candidate extends the recorded history by one sharp outcome. -/
theorem checkerWeight (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L)
    (r n : ℕ) (hn : n < m) (h : Fin n → Fin p) (a : Fin p) :
    RealCost (rows (D := D)) (checkerboardBallCount L D p r)
      (fun A ↦ checkerboardOrderedWeight A e r n h a) := by
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let H := reportedSites next
  let y := sharpOrderedLabels next (Fin.snoc h a)
  simp only [checkerboardOrderedWeight, dite_eq_left hn]
  by_cases useBall : checkerboardUseBall L r
  · simp only [checkerboardBallCount, checkerboardBallMask, ite_eq_left useBall]
    exact sparseBall hD H y (e ⟨n, hn⟩) r _ le_rfl
  · simp only [checkerboardBallCount, checkerboardBallMask, ite_eq_right useBall]
    exact activity (fun A ↦ bornDefectRows A H y) (sparseDefect H y) Finset.univ

/-- All candidate probabilities share the normalization sum and the
single counter returned by the checkerboard sampling program. -/
theorem checkerStep (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L)
    (r n : ℕ) (hn : n < m) (h : Fin n → Fin p) :
    VectorEval (rows (D := D)) (fun A ↦ checkerboardConditionalArithmetic A e r n h) := by
  exact normalizedEval (fun A ↦ checkerboardOrderedWeight A e r n h)
    (checkerboardBallCount L D p r)
    (fun A ↦ run_checkerboardConditionalArithmetic A e hD r hn h)
    (checkerWeight hD e r n hn h)

end PEPSProofs.Circuit

import PEPSProofs.CircuitCheckerStep
import PEPSProofs.CircuitNorm

/-! Candidate vectors for the measured-first sparse estimator and the
dense sampler. The estimates need not be accurate or even nonzero for
these arithmetic certificates. -/

namespace PEPSProofs.Circuit

open ReadoutBorn
open TNLean.PEPS (TorusVertex)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open TorusArithmetic (torusActivityCount torusEstimateCount)

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem sparseStep (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L) (r n : ℕ) (hn : n < m)
    (h : Fin n → Fin p) :
    VectorEval (rows (D := D)) (fun A ↦ orderedSharpSparseConditionalArithmetic A e r n h) := by
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let H := reportedSites next
  let y := fun a ↦ sharpOrderedLabels next (Fin.snoc h a)
  let W := fun (A : SquareTorusRows L D p) a ↦ bornSharpSparseOrderedArithmetic A H (y a) r
  let k := bornSharpSparseOrderedCount H D p r
  refine normalizedEval (fun A a ↦ (W A a).run.1) k ?_ (fun a ↦ (sparseWeight_spec hD H (y a) r).2)
  intro A
  rw [orderedSharpSparseConditionalArithmetic, dite_eq_left hn]
  apply run_countedNormalizedWeights (W A)
  intro a
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd ((sparseWeight_spec hD H (y a) r).1 A))

theorem denseStep (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) (n : ℕ)
    (hn : n < m) (h : Fin n → Fin p) :
    VectorEval (rows (D := D)) (fun A ↦ denseBathConditionalArithmetic A e hr n h) := by
  let k := torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1)
  refine normalizedEval (fun A ↦ denseBathOrderedWeight A e r n h) k
    (fun A ↦ run_denseBathConditionalArithmetic A e hD hr hn h) ?_
  intro a
  let A := fun T : SquareTorusRows L D p ↦ denseBathCandidateRows T e hn h a
  have ha : ∀ v s i, Cost rows 0 (fun T ↦ A T v s i) := by
    intro v s i
    exact sparseDefect _ _ v s i
  obtain ⟨c, hc, hb⟩ := prefixCircuit A ha hD hr
  have he : k = c := by
    have hzero := hc (fun _ _ _ ↦ 0)
    rw [run_torusPrefixArithmetic _ hD] at hzero
    exact hzero
  rw [← he] at hb
  simp only [run_torusPrefixArithmetic _ hD] at hb
  simp only [denseBathOrderedWeight, dite_eq_left hn]
  exact hb

end PEPSProofs.Circuit

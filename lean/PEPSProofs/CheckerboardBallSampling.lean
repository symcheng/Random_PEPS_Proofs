import PEPSProofs.AdaptiveSequentialSampling
import PEPSProofs.DenseBathSampling

/-! The counted sharp Born ball sampler used by the checkerboard proof.
Small periods and balls that do not fit the guard use exact contraction. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (normalizedMass transcript finiteTV)
open TorusArithmetic (torusActivityContraction run_torusActivityContraction
  torusActivityCount torusActivityCount_le)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Use a local mask only when the ball fits its guard and the period is
in the range of the checkerboard comparison. -/
def checkerboardUseBall (L r : ℕ) : Prop := 100 ≤ L ∧ 2 * r + 3 ≤ L

instance (L r : ℕ) : Decidable (checkerboardUseBall L r) :=
  inferInstanceAs (Decidable (100 ≤ L ∧ 2 * r + 3 ≤ L))

def checkerboardBallMask (root : TorusVertex L L) (r : ℕ) : Finset (TorusVertex L L) :=
  if checkerboardUseBall L r then torusPrefixBall root r else Finset.univ

def checkerboardBallCount (L D p r : ℕ) : ℕ :=
  if checkerboardUseBall L r then bornSparseBallCount L D p r else torusActivityCount L D p

private def checkerboardBallContraction (A : SquareTorusRows L D p) (root : TorusVertex L L) (r : ℕ) :
    Arithmetic ℝ :=
  if checkerboardUseBall L r then bornSparseBallArithmetic A root r (torusPrefixBall root r) le_rfl
  else torusActivityContraction A Finset.univ

omit [NeZero p] in
private theorem run_checkerboardBallContraction (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (root : TorusVertex L L) (r : ℕ) :
    (checkerboardBallContraction A root r).run =
      (partialContraction A (checkerboardBallMask root r),
        Multiplicative.ofAdd (checkerboardBallCount L D p r)) := by
  by_cases hl : checkerboardUseBall L r
  · simp only [checkerboardBallContraction, checkerboardBallMask, checkerboardBallCount, ite_eq_left hl]
    exact run_bornSparseBallArithmetic A hD root r (torusPrefixBall root r) le_rfl
  · simp only [checkerboardBallContraction, checkerboardBallMask, checkerboardBallCount, ite_eq_right hl]
    exact run_torusActivityContraction A Finset.univ

def checkerboardOrderedWeight {m : ℕ} (A : SquareTorusRows L D p) (e : Fin m ↪ TorusVertex L L)
    (r n : ℕ) (h : Fin n → Fin p) (a : Fin p) : ℝ :=
  if hn : n < m then
    partialContraction (denseBathCandidateRows A e hn h a)
      (checkerboardBallMask (e ⟨n, hn⟩) r)
  else 1

omit [Fact (2 < L)] [NeZero p] in
/-- The exact fallback gives the full sharp conditional weights. -/
theorem checkerboardOrderedWeight_eq_full {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) {r : ℕ} (hr : ¬ checkerboardUseBall L r)
    (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
    checkerboardOrderedWeight A e r n h a = sharpOrderedWeight A e n h a := by
  unfold checkerboardOrderedWeight sharpOrderedWeight
  split
  · simp only [denseBathCandidateRows, checkerboardBallMask, ite_eq_right hr]
  · rfl

/-- Count the contractions and normalization of a single ball-sampler kernel. -/
def checkerboardConditionalArithmetic {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r n : ℕ) (h : Fin n → Fin p) : Arithmetic (Vector ℝ p) :=
  if hn : n < m then
    countedNormalizedWeights (fun a ↦ checkerboardBallContraction (denseBathCandidateRows A e hn h a)
      (e ⟨n, hn⟩) r)
  else pure (Vector.ofFn fun _ ↦ (p : ℝ)⁻¹)

omit [NeZero p] in
theorem run_checkerboardConditionalArithmetic {m n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (hD : D ≠ 0) (r : ℕ) (hn : n < m) (h : Fin n → Fin p) :
    (checkerboardConditionalArithmetic A e r n h).run =
      (Vector.ofFn (normalizedMass (checkerboardOrderedWeight A e r n h)),
        Multiplicative.ofAdd (p * (checkerboardBallCount L D p r + 2))) := by
  rw [checkerboardConditionalArithmetic, dite_eq_left hn]
  exact run_countedNormalizedWeights _ _ _ fun a ↦ by
    rw [checkerboardOrderedWeight, dite_eq_left hn]
    exact run_checkerboardBallContraction _ hD _ r

def countedCheckerboardTranscript {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r : ℕ) (u : Fin m → unitInterval) : Arithmetic (Fin m → Fin p) :=
  countedCategoricalTranscript (checkerboardConditionalArithmetic A e r) m u

omit [Fact (2 < L)] [NeZero p] in
theorem checkerboardOrderedWeight_pos {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r : ℕ)
    (hA : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
    0 < checkerboardOrderedWeight A e r n h a := by
  unfold checkerboardOrderedWeight
  split
  · exact hA _ _ _
  · exact zero_lt_one

theorem countedCheckerboardTranscript_law {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r : ℕ) (hD : D ≠ 0)
    (hA : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) (h : Fin m → Fin p) :
    let Q := fun n g ↦ normalizedMass (checkerboardOrderedWeight A e r n g)
    (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval))
      {u | (countedCheckerboardTranscript A e r u).run.1 = h} =
      ENNReal.ofReal (transcript Q m h) := by
  intro Q
  have hK (n : ℕ) (hn : n < m) (g : Fin n → Fin p) :
      (checkerboardConditionalArithmetic A e r n g).run.1 = Vector.ofFn (Q n g) :=
    congrArg Prod.fst (run_checkerboardConditionalArithmetic A e hD r hn g)
  have hSet : {u | (countedCheckerboardTranscript A e r u).run.1 = h} =
      {u | categoricalTranscript Q m u = h} := by
    ext u
    change ((countedCategoricalTranscript (checkerboardConditionalArithmetic A e r) m u).run.1 = h) ↔ _
    rw [countedCategoricalTranscript_value _ Q m hK m le_rfl]
    rfl
  rw [hSet, categoricalTranscript_law Q
    (fun n g a ↦ (SequentialSampling.normalizedMass_pos _
      (checkerboardOrderedWeight_pos A e r hA n g) a).le)
    (fun n g ↦ SequentialSampling.sum_normalizedMass _ (checkerboardOrderedWeight_pos A e r hA n g))]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p] in
theorem checkerboardBallCount_le (hL : 0 < L) (hD : 2 ≤ D) (r : ℕ) :
    checkerboardBallCount L D p r ≤ (3 * p + 10) * D ^ (16 * r + 808) := by
  have hD₀ : 0 < D := by omega
  by_cases h : checkerboardUseBall L r
  · rw [checkerboardBallCount, ite_eq_left h]
    exact (bornSparseBallCount_le hL hD r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD₀ (by omega)))
  · rw [checkerboardBallCount, ite_eq_right h]
    have hSize : 8 * L + 8 ≤ 16 * r + 808 := by
      unfold checkerboardUseBall at h
      omega
    exact (torusActivityCount_le hL hD).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD₀ hSize))

/-- The cost is independent of the recorded outcomes. -/
theorem countedCheckerboardTranscript_cost {m : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r : ℕ) (hD : 2 ≤ D) (u : Fin m → unitInterval) :
    (countedCheckerboardTranscript A e r u).run.2.toAdd ≤
      m * p * ((3 * p + 10) * D ^ (16 * r + 808) + 4) := by
  let B := checkerboardBallCount L D p r
  have hD₀ : D ≠ 0 := by omega
  have hCond (n : ℕ) (hn : n < m) (h : Fin n → Fin p) :
      (checkerboardConditionalArithmetic A e r n h).run.2.toAdd ≤ p * (B + 2) := by
    rw [run_checkerboardConditionalArithmetic A e hD₀ r hn h]
    exact le_rfl
  refine (countedCategoricalTranscript_cost _ m (p * (B + 2)) hCond m le_rfl u).trans ?_
  calc
    _ = m * p * (B + 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (checkerboardBallCount_le (p := p) (NeZero.pos L) hD r) 4)

end PEPSProofs.ReadoutBorn

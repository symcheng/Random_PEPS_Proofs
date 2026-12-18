import PEPSProofs.CheckerboardWhiteGenerationActualAssignment
import PEPSProofs.CheckerboardWhiteGenerationPrefixReindex

/-! Identify the weighted prefixes from the actual arm tree with the
recipient-coordinate sum used by the white-generation factors. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

namespace ArmContinuation

omit [Fintype X] in
theorem scheduledDone_subset (arms : Finset X) (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (k : ℕ) (done : Finset X) (hDone : done ⊆ arms) :
    scheduledDone arms pick k done ⊆ arms := by
  induction k generalizing done with
  | zero => exact hDone
  | succ k ih =>
      rw [scheduledDone]
      split
      next hr =>
        exact ih _ (Finset.insert_subset (Finset.mem_sdiff.mp (pick (arms \ done) hr).property).1 hDone)
      next => exact hDone

variable (start : Cut G) (arms : Finset X)
variable (hSelected : arms ⊆ start.selected.image Prod.fst)
variable (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
variable (pick : ∀ r : Finset X, r.Nonempty → ↥r)
variable (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
variable (scalar : ∀ n, ArmContinuation start arms (n + 1) → ℝ)
variable (hScalar : ∀ n s, 0 ≤ scalar n s)
variable (terminal : ArmContinuation start arms 0 → ℝ)
variable (hTerminal : ∀ s, 0 ≤ terminal s)

local notation "R" => tree start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal

/-- Reindex a prefix from the start of a white generation by the finite
recipient-coordinate assignments in its actual history. The product of
matrix coefficients is common to all paths and the remaining factors
are the original fresh-input divisors. -/
theorem prefixMass_eq_sum_whiteArmChoices (black : X → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b)
    (hBlack : ∀ b ∈ arms, black b = true)
    (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed)) (hs : s.done = ∅) :
    let done := scheduledDone arms pick removed s.done \ s.done
    ∃ final : ArmChoices (whiteArmIncidence start black done) → ArmContinuation start arms remaining,
      (∀ choice, (final choice).done = done ∧ Cut.ArmDeletionHistory start arms
        (whiteArmInputFinsets start black done choice) done (final choice).cut) ∧
      ∀ f : ArmContinuation start arms remaining → ℝ,
        (R).prefixMass remaining removed s f =
          (∏ b ∈ done, matrix b) *
            ∑ choice : ArmChoices (whiteArmIncidence start black done),
              (∏ b : ↥done, 1 / (6 : ℝ) ^ ((start.freshNeighbors b.val).card -
                (whiteArmInputFinsets start black done choice b.val).card)) * f (final choice) := by
  intro done
  have hArms : done ⊆ arms :=
    Finset.sdiff_subset.trans (scheduledDone_subset arms pick removed s.done s.history.done_subset)
  let assignments := whiteArmAssignmentsEquiv start black done hColor (fun b hb => hBlack b (hArms hb))
  let paths := prefixInputsEquiv start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
    terminal hTerminal remaining removed s
  let final (choice : ArmChoices (whiteArmIncidence start black done)) :=
    (R).prefixEndpoint remaining removed s (paths.symm (assignments choice))
  refine ⟨final, ?_, ?_⟩
  · intro choice
    let path := paths.symm (assignments choice)
    have hDone : (final choice).done = done := by
      have h := tree_prefix_done start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
        terminal hTerminal remaining removed s path
      simpa only [done, hs, Finset.sdiff_empty] using h
    have hHistory : Cut.ArmDeletionHistory start arms (whiteArmInputFinsets start black done choice)
        (final choice).done (final choice).cut := by
      apply (final choice).history.congr_inputs
      intro b hb
      have hbDone : b ∈ done := hDone ▸ hb
      have hValue := congrArg (fun a => (a ⟨b, hbDone⟩).val) (paths.apply_symm_apply (assignments choice))
      exact hValue.symm
    refine ⟨hDone, ?_⟩
    exact Eq.mp (congrArg (fun processed => Cut.ArmDeletionHistory start arms
      (whiteArmInputFinsets start black done choice) processed (final choice).cut) hDone) hHistory
  · intro f
    rw [prefixMass_eq_sum_assignments, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv assignments _ _ fun choice => ?_
    rw [← mul_assoc, ← Finset.prod_coe_sort, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [mul_one_div]
    rfl

end ArmContinuation

end PEPSProofs.CheckerboardWhiteGeneration

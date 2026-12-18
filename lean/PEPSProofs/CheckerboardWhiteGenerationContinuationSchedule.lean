import PEPSProofs.CheckerboardWhiteGenerationContinuationTree

/-! A fixed rule based on the remaining arms gives the same processed
subset on every matrix prefix, independently of the retained-leg choices. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

namespace ArmContinuation

/-- The processed subset after advancing the arm order. -/
def scheduledDone (arms : Finset X) (pick : ∀ r : Finset X, r.Nonempty → ↥r) :
    ℕ → Finset X → Finset X
  | 0, done => done
  | k + 1, done =>
    if h : (arms \ done).Nonempty then
      scheduledDone arms pick k (insert (pick (arms \ done) h).val done)
    else done

variable {start : Cut G} {arms : Finset X} {n : ℕ}

@[simp]
theorem step_done (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done))
    (choice : ↥(start.freshNeighbors b.val).powerset)
    (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u) :
    (s.step b choice hSelected hIndependent).done = insert b.val s.done := by
  rfl

/-- Every actual prefix of the continuation tree processes exactly the
same scheduled subset at a fixed depth. -/
theorem tree_prefix_done (start : Cut G) (arms : Finset X)
    (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation start arms (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation start arms 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s) (remaining removed : ℕ)
    (s : ArmContinuation start arms (remaining + removed)) :
    let r := tree start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
    ∀ p : r.Prefix remaining removed s,
      (r.prefixEndpoint remaining removed s p).done = scheduledDone arms pick removed s.done := by
  intro r
  induction removed with
  | zero => intro p; rfl
  | succ k ih =>
      intro p
      change (r.prefixEndpoint remaining k (r.next (remaining + k) s p.1) p.2).done = _
      rw [ih]
      have hDone : (r.next (remaining + k) s p.1).done =
          insert (pick (arms \ s.done) s.remaining_nonempty).val s.done := by
        exact step_done s _ _ hSelected hIndependent
      rw [hDone, scheduledDone, dite_eq_left s.remaining_nonempty]

end ArmContinuation

end PEPSProofs.CheckerboardWhiteGeneration

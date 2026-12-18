import PEPSProofs.CheckerboardWhiteGenerationContinuationSchedule

/-! Actual continuation prefixes retain the preceding choices, and the
path weight is the product of the divisors of the newly processed arms. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

namespace ArmContinuation

variable {start : Cut G} {arms : Finset X} {n : ℕ}

@[simp]
theorem step_inputs (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done))
    (choice : ↥(start.freshNeighbors b.val).powerset)
    (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u) :
    (s.step b choice hSelected hIndependent).inputs = Function.update s.inputs b.val choice.val := by
  rfl

section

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

/-- Prefixes preserve all previously processed inputs. Each newly
processed arm has an input subset of its original fresh neighbors. -/
theorem tree_prefix_inputs (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed))
    (p : (R).Prefix remaining removed s) :
    let finish := (R).prefixEndpoint remaining removed s p
    s.done ⊆ finish.done ∧
      (∀ a ∈ s.done, finish.inputs a = s.inputs a) ∧
      (∀ a ∈ finish.done \ s.done, finish.inputs a ⊆ start.freshNeighbors a) := by
  induction removed with
  | zero =>
      exact ⟨Finset.Subset.rfl, fun _ _ => rfl, fun a ha => ((Finset.mem_sdiff.mp ha).2
        (Finset.mem_sdiff.mp ha).1).elim⟩
  | succ k ih =>
      let b := pick (arms \ s.done) s.remaining_nonempty
      let t := (R).next (remaining + k) s p.1
      let finish := (R).prefixEndpoint remaining k t p.2
      have hd : t.done = insert b.val s.done := step_done s b p.1 hSelected hIndependent
      have hi : t.inputs = Function.update s.inputs b.val p.1.val := step_inputs s b p.1 hSelected hIndependent
      obtain ⟨hSub, hSame, hLegal⟩ := ih t p.2
      change s.done ⊆ finish.done ∧
        (∀ a ∈ s.done, finish.inputs a = s.inputs a) ∧
        (∀ a ∈ finish.done \ s.done, finish.inputs a ⊆ start.freshNeighbors a)
      have hOld : s.done ⊆ t.done := by rw [hd]; exact Finset.subset_insert _ _
      refine ⟨hOld.trans hSub, ?_, ?_⟩
      · intro a ha
        have hne : a ≠ b.val := fun he => (Finset.mem_sdiff.mp b.property).2 (he ▸ ha)
        rw [hSame a (hOld ha), hi, Function.update_of_ne hne]
      · intro a ha
        obtain ⟨haFinish, haOld⟩ := Finset.mem_sdiff.mp ha
        by_cases he : a = b.val
        · subst a
          have hb : b.val ∈ t.done := by rw [hd]; exact Finset.mem_insert_self _ _
          rw [hSame _ hb, hi, Function.update_self]
          exact Finset.mem_powerset.mp p.1.property
        · apply hLegal a
          refine Finset.mem_sdiff.mpr ⟨haFinish, ?_⟩
          rw [hd]
          exact fun h => (Finset.mem_insert.mp h).elim he haOld

/-- The matrix path weight is exactly the product of the original arm
matrix coefficients divided by their retained-input divisors. -/
theorem tree_prefix_weight_eq_prod (remaining removed : ℕ)
    (s : ArmContinuation start arms (remaining + removed)) (p : (R).Prefix remaining removed s) :
    let finish := (R).prefixEndpoint remaining removed s p
    (R).prefixWeight remaining removed s p =
      ∏ b ∈ finish.done \ s.done, matrix b / (6 : ℝ) ^
        ((start.freshNeighbors b).card - (finish.inputs b).card) := by
  induction removed with
  | zero =>
      change (1 : ℝ) = ∏ b ∈ s.done \ s.done, matrix b / (6 : ℝ) ^
        ((start.freshNeighbors b).card - (s.inputs b).card)
      simp
  | succ k ih =>
      let b := pick (arms \ s.done) s.remaining_nonempty
      let t := (R).next (remaining + k) s p.1
      let finish := (R).prefixEndpoint remaining k t p.2
      have hd : t.done = insert b.val s.done := step_done s b p.1 hSelected hIndependent
      have hi : t.inputs = Function.update s.inputs b.val p.1.val := step_inputs s b p.1 hSelected hIndependent
      obtain ⟨hSub, hSame, _⟩ := tree_prefix_inputs start arms hSelected hIndependent pick matrix hMatrix
        scalar hScalar terminal hTerminal remaining k t p.2
      have hb : b.val ∈ t.done := by rw [hd]; exact Finset.mem_insert_self _ _
      have hNotDone := (Finset.mem_sdiff.mp b.property).2
      have hbFinish : b.val ∈ finish.done := hSub hb
      have hSplit : finish.done \ s.done = insert b.val (finish.done \ t.done) := by
        ext a
        by_cases he : a = b.val
        · subst a
          simp [hbFinish, hNotDone]
        · simp [hd, he]
      have hInput : finish.inputs b.val = p.1.val := by rw [hSame _ hb, hi, Function.update_self]
      change (matrix b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - p.1.val.card)) *
        (R).prefixWeight remaining k t p.2 =
          ∏ a ∈ finish.done \ s.done, matrix a / (6 : ℝ) ^
            ((start.freshNeighbors a).card - (finish.inputs a).card)
      rw [ih t p.2, hSplit, Finset.prod_insert (fun hh => (Finset.mem_sdiff.mp hh).2 hb), hInput]

end

end ArmContinuation

end PEPSProofs.CheckerboardWhiteGeneration

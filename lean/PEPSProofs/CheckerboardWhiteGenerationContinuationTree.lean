import PEPSProofs.CheckerboardStarWhiteArmAssignments
import PEPSProofs.CheckerboardWhiteGenerationMinkowski

/-! The finite continuation tree uses actual matrix deletions. Each
node chooses among the original inputs at its next black arm. -/

open scoped BigOperators

namespace PEPSProofs.FrontierFive.Cut

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- A history depends only on input assignments at its processed arms. -/
theorem ArmDeletionHistory.congr_inputs {start c : Cut G} {arms done : Finset X}
    {inputs other : X → Finset X}
    (history : ArmDeletionHistory start arms inputs done c)
    (h : ∀ b ∈ done, other b = inputs b) :
    ArmDeletionHistory start arms other done c := by
  induction history with
  | initial => exact .initial
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
    have hPrior := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    have hSame := h b (Finset.mem_insert_self _ _)
    have hOther : other b ⊆ priorCut.freshNeighbors b := hSame.symm ▸ hInputs
    simpa only [hSame] using hPrior.deletion b hb hSelected hOther

end PEPSProofs.FrontierFive.Cut

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- An actual prefix with a specified number of original arms left. -/
structure ArmContinuation (start : Cut G) (arms : Finset X) (n : ℕ) where
  cut : Cut G
  done : Finset X
  inputs : X → Finset X
  history : Cut.ArmDeletionHistory start arms inputs done cut
  count_remaining : (arms \ done).card = n

namespace ArmContinuation

variable {start : Cut G} {arms : Finset X} {n : ℕ}

def initial (start : Cut G) (arms : Finset X) : ArmContinuation start arms arms.card :=
  ⟨start, ∅, fun _ => ∅, .initial, by simp⟩

/-- A positive index supplies a remaining arm for any rule choosing
one based on the remaining subset. -/
theorem remaining_nonempty (s : ArmContinuation start arms (n + 1)) :
    (arms \ s.done).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.count_remaining]
  exact Nat.zero_lt_succ n

/-- At depth zero all original arms have been processed. -/
theorem done_eq_of_zero (s : ArmContinuation start arms 0) : s.done = arms :=
  s.history.done_subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp s.count_remaining))

/-- Specializing to a white root, the terminal states of the tree are
all-white cuts. -/
theorem complete_white (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {a b}, G.Adj a b → black a ≠ black b)
    (x : X) (hx : black x = false) (J : Finset X) (hJ : J ⊆ old.freshNeighbors x)
    (s : ArmContinuation (old.eraseRoot x J hJ true) J 0) :
    s.cut.blackSelected black = ∅ := by
  rw [old.whiteRoot_armHistory_blackSelected black hWhite hColor x hx J hJ true s.history,
    s.done_eq_of_zero, Finset.sdiff_self, Finset.image_empty]

/-- Processing one chosen arm with a legal original input continues
the actual matrix deletion and decreases the remaining count. -/
def step (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done))
    (choice : ↥(start.freshNeighbors b.val).powerset)
    (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u) : ArmContinuation start arms n := by
  let inputs := Function.update s.inputs b.val choice.val
  obtain ⟨hb, hNotDone⟩ := Finset.mem_sdiff.mp b.property
  have hPrefix : Cut.ArmDeletionHistory start arms inputs s.done s.cut := by
    refine s.history.congr_inputs fun a ha => ?_
    have hne : a ≠ b.val := fun he => hNotDone (he ▸ ha)
    exact Function.update_of_ne hne _ _
  have hInputEq : inputs b.val = choice.val := Function.update_self ..
  have hInput : inputs b.val ⊆ start.freshNeighbors b.val := by
    rw [hInputEq]
    exact Finset.mem_powerset.mp choice.property
  obtain ⟨hSelectedNow, hInputsNow⟩ := hPrefix.legal_next (hSelected hb) hNotDone
    (hIndependent b.val hb) hInput
  refine ⟨s.cut.eraseRoot b.val (inputs b.val) hInputsNow true, insert b.val s.done, inputs,
    hPrefix.deletion b.val hb hSelectedNow hInputsNow, ?_⟩
  have hRemaining : arms \ insert b.val s.done = (arms \ s.done).erase b.val := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  rw [hRemaining, Finset.card_erase_of_mem b.property, s.count_remaining]
  omega

/-- The finite weighted tree of actual continuations for a chosen arm
order. The local matrix coefficient is multiplied by the exact
input divisor on every edge. -/
noncomputable def tree (start : Cut G) (arms : Finset X)
    (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation start arms (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation start arms 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s) : BlackArmTree (ArmContinuation start arms) where
  Choice n s := ↥(start.freshNeighbors (pick (arms \ s.done) s.remaining_nonempty).val).powerset
  choiceFintype _ _ := inferInstance
  next _ s choice := s.step (pick (arms \ s.done) s.remaining_nonempty) choice hSelected hIndependent
  weight _ s choice :=
    let b := (pick (arms \ s.done) s.remaining_nonempty).val
    matrix b / (6 : ℝ) ^ ((start.freshNeighbors b).card - choice.val.card)
  weight_nonneg _ _ _ := div_nonneg (hMatrix _) (by positivity)
  scalar := scalar
  scalar_nonneg := hScalar
  terminal := terminal
  terminal_nonneg := hTerminal

end ArmContinuation

end PEPSProofs.CheckerboardWhiteGeneration

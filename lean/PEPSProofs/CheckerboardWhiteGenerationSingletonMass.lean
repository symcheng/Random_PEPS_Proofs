import PEPSProofs.CheckerboardWhiteGenerationPrefixReindex
import PEPSProofs.CheckerboardWhiteGenerationSingletonHistory

/-! The sole prefix with no retained inputs has a known coefficient in
the white singleton comparison. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration.ArmContinuation

open FrontierFive

variable {X : Type*} [Fintype X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

section

variable [DecidableEq X]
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

/-- The part of a weighted prefix sum in which all processed arms kept
zero inputs is one path, with one full input divisor per processed arm. -/
theorem prefixMass_emptyInputs (remaining removed : ℕ)
    (initial : ArmContinuation start arms (remaining + removed)) (hInitial : initial.done = ∅)
    (f : ArmContinuation start arms remaining → ℝ) :
    let done := scheduledDone arms pick removed initial.done \ initial.done
    let e := prefixInputsEquiv start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
      terminal hTerminal remaining removed initial
    let empty : PrefixInputAssignments start arms pick remaining removed initial :=
      fun _ => ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    (R).prefixMass remaining removed initial
      (fun s => if ∀ b ∈ s.done, s.inputs b = ∅ then f s else 0) =
      (∏ b : ↥done, matrix b.val / (6 : ℝ) ^ (start.freshNeighbors b.val).card) *
        f ((R).prefixEndpoint remaining removed initial (e.symm empty)) := by
  intro done e empty
  classical
  let final (a : PrefixInputAssignments start arms pick remaining removed initial) :=
    (R).prefixEndpoint remaining removed initial (e.symm a)
  have hInputs (a : PrefixInputAssignments start arms pick remaining removed initial) (b : ↥done) :
      (final a).inputs b.val = (a b).val :=
    congrArg (fun inputs => (inputs b).val) (e.apply_symm_apply a)
  have hDone (a : PrefixInputAssignments start arms pick remaining removed initial) : (final a).done = done := by
    have h := tree_prefix_done start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal
      hTerminal remaining removed initial (e.symm a)
    simpa only [done, hInitial, Finset.sdiff_empty] using h
  have hEmpty (a : PrefixInputAssignments start arms pick remaining removed initial) :
      (∀ b ∈ (final a).done, (final a).inputs b = ∅) ↔ a = empty := by
    rw [hDone a]
    constructor
    · intro h
      funext b
      exact Subtype.ext ((hInputs a b).symm.trans (h b.val b.property))
    · rintro rfl b hb
      exact hInputs empty ⟨b, hb⟩
  rw [prefixMass_eq_sum_assignments]
  change (∑ a : PrefixInputAssignments start arms pick remaining removed initial,
    (∏ b : ↥done, matrix b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - (a b).val.card)) *
      (if ∀ b ∈ (final a).done, (final a).inputs b = ∅ then f (final a) else 0)) = _
  simp only [hEmpty, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    empty, Finset.card_empty, Nat.sub_zero]
  rfl

end

/-- Within an actual single-white-root generation, the last arm's
spectator-free charge occurs with exactly the full omission factor of
the preceding black arms. -/
theorem prefixMass_spectatorless_lastArm [LinearOrder X] (old : Cut G) (x : X)
    (hOld : ReadoutBorn.CheckerboardStar.spectators old x = ∅)
    (arms : Finset X) (hArms : arms ⊆ old.freshNeighbors x)
    (hSelected : arms ⊆ (old.eraseRoot x arms hArms true).selected.image Prod.fst)
    (hIndependent : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation (old.eraseRoot x arms hArms true) arms (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation (old.eraseRoot x arms hArms true) arms 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s) (removed : ℕ)
    (initial : ArmContinuation (old.eraseRoot x arms hArms true) arms (1 + removed))
    (hInitial : initial.done = ∅) (b : X)
    (hLast : arms \ scheduledDone arms pick removed initial.done = {b})
    (f : ArmContinuation (old.eraseRoot x arms hArms true) arms 1 → ℝ) :
    let start := old.eraseRoot x arms hArms true
    let done := scheduledDone arms pick removed initial.done \ initial.done
    let r := tree start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
    let e := prefixInputsEquiv start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
      terminal hTerminal 1 removed initial
    let empty : PrefixInputAssignments start arms pick 1 removed initial :=
      fun _ => ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    r.prefixMass 1 removed initial
      (fun s => if ReadoutBorn.CheckerboardStar.spectators s.cut b = ∅ then f s else 0) =
      (∏ a : ↥done, matrix a.val / (6 : ℝ) ^ (start.freshNeighbors a.val).card) *
        f (r.prefixEndpoint 1 removed initial (e.symm empty)) := by
  intro start done r e empty
  have hMass := prefixMass_emptyInputs start arms hSelected hIndependent pick matrix hMatrix scalar
    hScalar terminal hTerminal 1 removed initial hInitial f
  dsimp only at hMass
  rw [← hMass]
  unfold BlackArmTree.prefixMass
  refine Finset.sum_congr rfl fun p _ => ?_
  let s := r.prefixEndpoint 1 removed initial p
  have hDone : s.done = scheduledDone arms pick removed initial.done :=
    tree_prefix_done start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal
      hTerminal 1 removed initial p
  have hLast' : arms \ s.done = {b} := by rw [hDone, hLast]
  have hNoSpectators := Cut.whiteSingleton_armHistory_spectators_empty_iff old x hOld hArms
    s.history hIndependent b hLast'
  change r.prefixWeight 1 removed initial p *
      (if ReadoutBorn.CheckerboardStar.spectators s.cut b = ∅ then f s else 0) =
    r.prefixWeight 1 removed initial p * (if ∀ a ∈ s.done, s.inputs a = ∅ then f s else 0)
  by_cases hEmpty : ∀ a ∈ s.done, s.inputs a = ∅
  · simp only [ite_eq_left (hNoSpectators.mpr hEmpty), ite_eq_left hEmpty]
  · simp only [ite_eq_right (mt hNoSpectators.mp hEmpty), ite_eq_right hEmpty]

end PEPSProofs.CheckerboardWhiteGeneration.ArmContinuation

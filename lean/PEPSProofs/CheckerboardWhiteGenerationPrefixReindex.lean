import PEPSProofs.CheckerboardWhiteGenerationContinuationWeights

/-! Reindex the actual matrix prefixes by independent assignments of
retained inputs to the arms processed along the scheduled prefix. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

namespace ArmContinuation

omit [Fintype X] in
/-- A scheduled prefix never removes an entry from the processed set. -/
theorem subset_scheduledDone (arms : Finset X) (pick : ∀ r : Finset X, r.Nonempty → ↥r) (k : ℕ)
    (done : Finset X) : done ⊆ scheduledDone arms pick k done := by
  induction k generalizing done with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      rw [scheduledDone]
      split
      · exact (Finset.subset_insert _ _).trans (ih _)
      · exact Finset.Subset.rfl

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

private theorem prefix_done' (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed))
    (p : (R).Prefix remaining removed s) :
    ((R).prefixEndpoint remaining removed s p).done = scheduledDone arms pick removed s.done :=
  tree_prefix_done start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
    remaining removed s p

private theorem prefix_eq_of_inputs (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed))
    (p q : (R).Prefix remaining removed s)
    (h : ∀ a ∈ scheduledDone arms pick removed s.done \ s.done,
      ((R).prefixEndpoint remaining removed s p).inputs a =
        ((R).prefixEndpoint remaining removed s q).inputs a) : p = q := by
  induction removed with
  | zero => exact @Subsingleton.elim PUnit _ p q
  | succ k ih =>
      let b := pick (arms \ s.done) s.remaining_nonempty
      change (Σ c : ↥(start.freshNeighbors b.val).powerset,
        (R).Prefix remaining k ((R).next (remaining + k) s c)) at p q
      obtain ⟨pFirst, pTail⟩ := p
      obtain ⟨qFirst, qTail⟩ := q
      let t (c : ↥(start.freshNeighbors b.val).powerset) := (R).next (remaining + k) s c
      have hd (c : ↥(start.freshNeighbors b.val).powerset) : (t c).done = insert b.val s.done :=
        step_done s b c hSelected hIndependent
      have hSame (c : ↥(start.freshNeighbors b.val).powerset) (path : (R).Prefix remaining k (t c)) :
          ((R).prefixEndpoint remaining k (t c) path).inputs b.val = c.val := by
        have hMem : b.val ∈ (t c).done := by rw [hd]; exact Finset.mem_insert_self _ _
        have hPrev := (tree_prefix_inputs start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
          terminal hTerminal remaining k (t c) path).2.1
        rw [hPrev b.val hMem, show (t c).inputs = Function.update s.inputs b.val c.val from
          step_inputs s b c hSelected hIndependent, Function.update_self]
      have hb : b.val ∈ scheduledDone arms pick (k + 1) s.done \ s.done := by
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp b.property).2⟩
        rw [scheduledDone, dite_eq_left s.remaining_nonempty]
        exact subset_scheduledDone arms pick k _ (Finset.mem_insert_self _ _)
      have hFirst : pFirst = qFirst := by
        apply Subtype.ext
        have hHead := h b.val hb
        change ((R).prefixEndpoint remaining k (t pFirst) pTail).inputs b.val =
          ((R).prefixEndpoint remaining k (t qFirst) qTail).inputs b.val at hHead
        simpa only [hSame] using hHead
      subst qFirst
      have hTail : pTail = qTail := by
        apply ih (t pFirst) pTail qTail
        intro a ha
        obtain ⟨haDone, haFresh⟩ := Finset.mem_sdiff.mp ha
        apply h a
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [scheduledDone, dite_eq_left s.remaining_nonempty, ← hd pFirst]
          exact haDone
        · intro haOld
          exact haFresh (hd pFirst ▸ Finset.mem_insert_of_mem haOld)
      exact congrArg (Sigma.mk pFirst) hTail

private theorem exists_prefix_with_inputs (remaining removed : ℕ)
    (s : ArmContinuation start arms (remaining + removed)) (chosen : X → Finset X)
    (h : ∀ a ∈ scheduledDone arms pick removed s.done \ s.done, chosen a ⊆ start.freshNeighbors a) :
    ∃ p : (R).Prefix remaining removed s,
      ∀ a ∈ scheduledDone arms pick removed s.done \ s.done,
        ((R).prefixEndpoint remaining removed s p).inputs a = chosen a := by
  induction removed generalizing chosen with
  | zero =>
      refine ⟨PUnit.unit, ?_⟩
      intro a ha
      exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1).elim
  | succ k ih =>
      let b := pick (arms \ s.done) s.remaining_nonempty
      have hNotDone := (Finset.mem_sdiff.mp b.property).2
      have hb : b.val ∈ scheduledDone arms pick (k + 1) s.done \ s.done := by
        refine Finset.mem_sdiff.mpr ⟨?_, hNotDone⟩
        rw [scheduledDone, dite_eq_left s.remaining_nonempty]
        exact subset_scheduledDone arms pick k _ (Finset.mem_insert_self _ _)
      let first : (R).Choice (remaining + k) s := ⟨chosen b.val, Finset.mem_powerset.mpr (h b.val hb)⟩
      let t := (R).next (remaining + k) s first
      have hd : t.done = insert b.val s.done := step_done s b first hSelected hIndependent
      have hSchedule : scheduledDone arms pick k t.done = scheduledDone arms pick (k + 1) s.done := by
        rw [hd, scheduledDone, dite_eq_left s.remaining_nonempty]
      have hNext : scheduledDone arms pick k t.done \ t.done ⊆
          scheduledDone arms pick (k + 1) s.done \ s.done := by
        intro a ha
        obtain ⟨haDone, haFresh⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hSchedule ▸ haDone, fun ho =>
          haFresh (hd ▸ Finset.mem_insert_of_mem ho)⟩
      obtain ⟨p, hp⟩ := ih t chosen (fun a ha => h a (hNext ha))
      refine ⟨⟨first, p⟩, ?_⟩
      intro a ha
      change ((R).prefixEndpoint remaining k t p).inputs a = chosen a
      obtain ⟨haDone, haFresh⟩ := Finset.mem_sdiff.mp ha
      by_cases he : a = b.val
      · subst a
        have ht : b.val ∈ t.done := by rw [hd]; exact Finset.mem_insert_self _ _
        have hKeep := (tree_prefix_inputs start arms hSelected hIndependent pick matrix hMatrix scalar
          hScalar terminal hTerminal remaining k t p).2.1 b.val ht
        rw [hKeep, show t.inputs = Function.update s.inputs b.val first.val from
          step_inputs s b first hSelected hIndependent, Function.update_self]
      · apply hp a
        rw [hSchedule, hd]
        exact Finset.mem_sdiff.mpr ⟨haDone, fun hh => (Finset.mem_insert.mp hh).elim he haFresh⟩

/-- All choices for the arms scheduled along a prefix, expressed using
the fresh neighborhoods in the original cut. -/
abbrev PrefixInputAssignments (remaining removed : ℕ)
    (s : ArmContinuation start arms (remaining + removed)) :=
  (a : ↥(scheduledDone arms pick removed s.done \ s.done)) → ↥(start.freshNeighbors a.val).powerset

/-- Read each newly processed arm's retained inputs at the endpoint
of its actual matrix prefix. -/
noncomputable def prefixInputs (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed))
    (p : (R).Prefix remaining removed s) : PrefixInputAssignments start arms pick remaining removed s :=
  fun a => ⟨((R).prefixEndpoint remaining removed s p).inputs a.val, Finset.mem_powerset.mpr <|
    (tree_prefix_inputs start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
      remaining removed s p).2.2 _ <|
      (prefix_done' start arms hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
        remaining removed s p).symm ▸ a.property⟩

/-- Each independent choice of retained inputs for the scheduled arms
corresponds to exactly one actual prefix of the chosen order. -/
noncomputable def prefixInputsEquiv (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed)) :
    (R).Prefix remaining removed s ≃ PrefixInputAssignments start arms pick remaining removed s := by
  let encode := prefixInputs start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
    terminal hTerminal remaining removed s
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro p q hp
    apply prefix_eq_of_inputs start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
      terminal hTerminal remaining removed s p q
    intro a ha
    exact congrArg Subtype.val (congrFun hp ⟨a, ha⟩)
  · intro input
    let chosen (b : X) := if hb : b ∈ scheduledDone arms pick removed s.done \ s.done then
      (input ⟨b, hb⟩).val else ∅
    have h (b : X) (hb : b ∈ scheduledDone arms pick removed s.done \ s.done) :
        chosen b ⊆ start.freshNeighbors b := by
      simp only [chosen, dite_eq_left hb]
      exact Finset.mem_powerset.mp (input ⟨b, hb⟩).property
    obtain ⟨p, hp⟩ := exists_prefix_with_inputs start arms hSelected hIndependent pick matrix hMatrix
      scalar hScalar terminal hTerminal remaining removed s chosen h
    refine ⟨p, funext fun a => Subtype.ext ?_⟩
    change ((R).prefixEndpoint remaining removed s p).inputs a.val = (input a).val
    rw [hp a.val a.property]
    simp only [chosen, dite_eq_left a.property]

/-- Reindex the actual weighted prefix sum by input assignments, with
each factor computed from the original arm profile. -/
theorem prefixMass_eq_sum_assignments (remaining removed : ℕ) (s : ArmContinuation start arms (remaining + removed))
    (f : ArmContinuation start arms remaining → ℝ) :
    let e := prefixInputsEquiv start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
      terminal hTerminal remaining removed s
    (R).prefixMass remaining removed s f =
      ∑ a : PrefixInputAssignments start arms pick remaining removed s,
        (∏ b, matrix b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - (a b).val.card)) *
          f ((R).prefixEndpoint remaining removed s (e.symm a)) := by
  intro e
  unfold BlackArmTree.prefixMass
  refine Fintype.sum_equiv e _ _ fun p => ?_
  rw [e.symm_apply_apply p]
  congr 1
  have hWeight := tree_prefix_weight_eq_prod start arms hSelected hIndependent pick matrix hMatrix scalar
    hScalar terminal hTerminal remaining removed s p
  dsimp only at hWeight
  rw [hWeight, prefix_done' start arms hSelected hIndependent pick matrix hMatrix scalar hScalar
    terminal hTerminal remaining removed s p]
  exact (Finset.prod_coe_sort _ _).symm

end

end ArmContinuation

end PEPSProofs.CheckerboardWhiteGeneration

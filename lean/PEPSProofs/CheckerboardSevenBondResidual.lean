import PEPSProofs.CheckerboardSevenBondAttachment
import PEPSProofs.CheckerboardSevenBondCuts

/-! Split the common route whenever all remaining directions point into the seed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {black : TorusVertex L L → Bool} {C W U T : Finset (TorusVertex L L)}
  {p q : TorusVertex L L → ℕ} {b : CheckerboardSevenBlock} {k : ℕ} {A Z a z : ℝ≥0∞}

theorem move_subset (hm : Move black U p T q b k) : T ⊆ U := by
  cases hm with
  | dark | light => exact Finset.subset_insert _ _
  | pair => exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

theorem route_subset (hr : Route black C T p A Z) : C ⊆ T := by
  induction hr with
  | start => exact Finset.Subset.refl _
  | extend _ hm _ ih => exact ih.trans (move_subset hm)

/-- Directions to seed sites can be discarded. Every other recipient must be paid. -/
def settled (C U : Finset TV) (p : TV → ℕ) : Prop :=
  ∀ x ∈ U, x ∉ C → p x = 0

def legalStep (black : TV → Bool) (s t : Finset TV × (TV → ℕ)) : Prop :=
  Pending black s.1 s.2 ∧ ∃ b k, Move black s.1 s.2 t.1 t.2 b k

/-- Only cuts attained from the full halo with no pending directions are tested. -/
def reached (black : TV → Bool) (R U : Finset TV) (p : TV → ℕ) : Prop :=
  Relation.ReflTransGen (legalStep black) (R, 0) (U, p)

theorem reached_step {R : Finset TV} (hr : reached black R U p)
    (hp : Pending black U p) (hm : Move black U p T q b k) : reached black R T q := by
  exact Relation.ReflTransGen.tail hr ⟨hp, b, k, hm⟩

/-- An unfinished segment starts settled at W and stops at U. Every move already
in it has left at least one pending direction outside C. -/
inductive Outstanding (black : TV → Bool) (C R : Finset TV) :
    Finset TV → Finset TV → (TV → ℕ) → ℝ≥0∞ → ℝ≥0∞ → Prop
  | empty {U : Finset TV} {p : TV → ℕ} (h : settled C U p)
      (hr : reached black R U p) :
      Outstanding black C R U U p 1 1
  | step {W U T : Finset TV} {p q : TV → ℕ} {b : CheckerboardSevenBlock}
      {k : ℕ} {a z : ℝ≥0∞} (ho : Outstanding black C R W U p a z)
      (hp : Pending black U p) (hm : Move black U p T q b k) (hn : ¬ settled C T q) :
      Outstanding black C R W T q
        (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
        (z * ENNReal.ofReal (tracedTarget b k : ℝ))

theorem outstanding_subset {R : Finset TV} (ho : Outstanding black C R W U p a z) : U ⊆ W := by
  induction ho with
  | empty => exact Finset.Subset.refl _
  | step _ _ hm _ ih => exact (move_subset hm).trans ih

theorem outstanding_reached {R : Finset TV} (ho : Outstanding black C R W U p a z) :
    reached black R U p := by
  induction ho with
  | empty _ hr => exact hr
  | step _ hp hm _ ih => exact reached_step ih hp hm

theorem settled_before (hp : Pending black U p) (hm : Move black U p T q b k)
    (hs : settled C T q) (hk : k = 0) : settled C U p := by
  have drop {w : TV} (h : settled C T (sendTo p w)) : settled C T p := by
    intro x hx hn
    have hh := h x hx hn
    unfold sendTo at hh
    omega
  cases hm with
  | dark hx hb hi =>
    intro v hv hn
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hk
    exact hs v hv hn
  | light hy hb hj hw hyw hc =>
    intro v hv hn
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (hp v (Finset.mem_insert_self _ _)).2 hb
    exact drop hs v hv hn
  | pair hx hy hxy hb hl hi hj hw hyw hc =>
    intro v hv hn
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hk
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (hp v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2 hl
    exact drop hs v hv hn

theorem settled_empty {R : Finset TV} (ho : Outstanding black C R W U p a z) (hs : settled C U p) :
    W = U ∧ a = 1 ∧ z = 1 := by
  cases ho with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | step _ _ _ hn => exact (hn hs).elim

theorem plain_move {H : Finset TV} (y : H → Fin 2) (B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (hm : Move black U p T q b k)
    (hb : b.internalEdge ≠ 1) (hk : k = 0) :
    afterSeed Γ H y B T U (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  cases hm with
  | @dark T p x i hx _ hi =>
    rw [hk]
    exact single_block H y B T hx hi (dark := true) (fun _ ↦ rfl)
  | @light T p v w i hv hl hi _ _ _ =>
    apply single_block H y B T hv hi (dark := false)
    intro h
    exact (Bool.false_ne_true (hl.symm.trans (hH v h))).elim
  | pair => exact (hb rfl).elim

def needsSegment (b : CheckerboardSevenBlock) (k : ℕ) : Prop :=
  b.internalEdge = 1 ∨ 0 < k

/-- Test only the selected final moves of a segment. W is its upper cut and T its lower cut. -/
def SegmentChecks (test : CheckerboardSevenBlock → ℕ → Prop) (black : TV → Bool)
    (C R H : Finset TV) (y : H → Fin 2) (B : Finset TV) : Prop :=
  ∀ {W U T : Finset TV} {p q : TV → ℕ} {b : CheckerboardSevenBlock} {k : ℕ}
    {a z A Z : ℝ≥0∞}, Outstanding black C R W U p a z → Pending black U p →
    Move black U p T q b k → Route black C T q A Z → settled C T q →
    test b k →
    afterSeed Γ H y B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ))

theorem close_segment {H R B : Finset TV} {y : H → Fin 2}
    (hH : ∀ v ∈ H, black v = true) (hc : SegmentChecks needsSegment black C R H y B)
    (ho : Outstanding black C R W U p a z) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hr : Route black C T q A Z) (hs : settled C T q) :
    afterSeed Γ H y B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  by_cases hh : b.internalEdge = 1 ∨ 0 < k
  · exact hc ho hp hm hr hs hh
  have hk := Nat.eq_zero_of_not_pos (not_or.mp hh).2
  obtain ⟨rfl, rfl, rfl⟩ := settled_empty ho (settled_before hp hm hs hk)
  rw [one_mul, one_mul]
  exact plain_move y B hH hm (not_or.mp hh).1 hk

/-- A segment can pay the two prices separately or use a common product budget. -/
def Closes (black : TV → Bool) (C R : Finset TV)
    (J : Finset TV → Finset TV → ℝ≥0∞ → ℝ≥0∞ → Prop) : Prop :=
  ∀ {W U T : Finset TV} {p q : TV → ℕ} {b : CheckerboardSevenBlock} {k : ℕ}
    {a z A Z : ℝ≥0∞}, Outstanding black C R W U p a z → Pending black U p →
    Move black U p T q b k → Route black C T q A Z → settled C T q →
    J T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ))

theorem route_fold {R : Finset TV}
    {J : Finset TV → Finset TV → ℝ≥0∞ → ℝ≥0∞ → Prop}
    (h₀ : J C C 1 1)
    (hcomp : ∀ {T W : Finset TV} {A Z a z : ℝ≥0∞}, C ⊆ T → T ⊆ W →
      J C T A Z → J T W a z → J C W (a * A) (z * Z))
    (hclose : Closes black C R J)
    (hr : Route black C U p A Z) (ho : Outstanding black C R W U p a z) :
    J C W (a * A) (z * Z) := by
  induction hr generalizing W a z with
  | start =>
    obtain ⟨rfl, rfl, rfl⟩ := settled_empty ho (fun _ h hn ↦ (hn h).elim)
    rw [one_mul]
    exact h₀
  | @extend T U p q b k A Z hp hm hr ih =>
    rw [← mul_assoc, ← mul_assoc]
    by_cases hs : settled C T q
    · have ht := (move_subset hm).trans (outstanding_subset ho)
      have h := ih (.empty hs (reached_step (outstanding_reached ho) hp hm))
      rw [one_mul, one_mul] at h
      exact hcomp (route_subset hr) ht h (hclose ho hp hm hr hs)
    exact ih (.step ho hp hm hs)

theorem segment_induction {H R B : Finset TV} {y : H → Fin 2}
    (hH : ∀ v ∈ H, black v = true) (hc : SegmentChecks needsSegment black C R H y B)
    (hr : Route black C U p A Z) (ho : Outstanding black C R W U p a z) :
    afterSeed Γ H y B C W (a * A) (z * Z) := by
  exact route_fold (J := afterSeed Γ H y B) (afterSeed_empty H y B C)
    (fun h t u v ↦ attach_block h t u v)
    (fun h s m r e ↦ close_segment hH hc h s m r e) hr ho

theorem remainder_of_segments {H B : Finset TV} {y : H → Fin 2}
    (hH : ∀ v ∈ H, black v = true) (hc : SegmentChecks needsSegment black C U H y B)
    (hr : Route black C U 0 A Z) :
    afterSeed Γ H y B C U A Z := by
  simpa only [one_mul] using segment_induction hH hc hr
    (.empty (fun _ _ _ ↦ rfl) Relation.ReflTransGen.refl)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

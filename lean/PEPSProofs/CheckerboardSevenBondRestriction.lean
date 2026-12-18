import PEPSProofs.CheckerboardSevenBondDeletion

/-! Compute the exact free numerator on each mask using restricted eight-label spins. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "len" => wickSpinLength
local notation "dist₈" => wickSpinDistance

def inactiveSlots (P : Pattern) : List (Fin 8) :=
  (List.finRange 8).filter fun j ↦ decide (pairOf j ∉ P)

def restrictSpin (P : Pattern) (x : WickEightSpin) : WickEightSpin :=
  (inactiveSlots P).foldr deleteSlot x

theorem deleteSlots_fixed (js : List (Fin 8)) (x : WickEightSpin) {k : Fin 8} (h : k ∈ js) :
    js.foldr deleteSlot x k = k := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    rw [List.foldr_cons]
    apply deleteSlot_fixed
    rcases List.mem_cons.mp h with rfl | ht
    · exact .inl rfl
    exact .inr (ih ht)

theorem restrictSpin_fixes (P : Pattern) (x : WickEightSpin) :
    fixesOutside P (restrictSpin P x) := by
  intro j hj
  apply deleteSlots_fixed
  simp [inactiveSlots, hj]

theorem loops_deleteSlots {P : Pattern} (x y : WickEightSpin) (js : List (Fin 8))
    (h : ∀ j ∈ js, pairOf j ∉ P) :
    loops (wiring (js.foldr deleteSlot x) (js.foldr deleteSlot y) P) +
      len (js.foldr deleteSlot x) + len (js.foldr deleteSlot y) =
        loops (wiring x y P) + len x + len y := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldr_cons, List.foldr_cons, loops_delete_pair (h j List.mem_cons_self)]
    exact ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)

theorem loops_restrict (P : Pattern) (x y : WickEightSpin) :
    loops (wiring x y P) + 2 * P.card + len x + len y +
      dist₈ (restrictSpin P x) (restrictSpin P y) =
        16 + len (restrictSpin P x) + len (restrictSpin P y) := by
  have hd : loops (wiring (restrictSpin P x) (restrictSpin P y) P) +
      len (restrictSpin P x) + len (restrictSpin P y) =
        loops (wiring x y P) + len x + len y :=
    loops_deleteSlots x y (inactiveSlots P) fun _ hj ↦ of_decide_eq_true (List.mem_filter.mp hj).2
  have hf := loops_fill (restrictSpin_fixes P x) (restrictSpin_fixes P y)
  have ht := loops_full (restrictSpin P x) (restrictSpin P y)
  omega

theorem freeNumerator_restrict (P : Pattern) (x y : WickEightSpin) :
    freeNumerator x y P = 7 ^ (14 + len (restrictSpin P x) + len (restrictSpin P y) -
      (len x + len y + dist₈ (restrictSpin P x) (restrictSpin P y))) := by
  have h := loops_restrict P x y
  rw [freeNumerator]
  split
  · next hp =>
      subst P
      have hempty (u : WickEightSpin) : restrictSpin ∅ u = 1 :=
        Equiv.ext fun j ↦ restrictSpin_fixes ∅ u j (Finset.notMem_empty _)
      simp [hempty, wickSpinDistance, wickSpinLength]
  congr 1
  omega

end PEPSProofs.ReadoutBorn.CheckerboardSeven

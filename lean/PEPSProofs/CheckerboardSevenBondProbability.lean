import PEPSProofs.CheckerboardSevenBondColumns

/-! Evaluate the exact rational minimum, including the shortcut for an unobserved third column. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096
local notation "W" => ReadoutEightWindow

def lowerFold {α : Type*} (f : α → ℚ) (xs : List α) : ℚ :=
  xs.foldr (fun u v ↦ min (f u) v) 1

theorem le_lowerFold {α : Type*} (f : α → ℚ) (xs : List α) (r : ℝ) :
    r ≤ (lowerFold f xs : ℝ) ↔ r ≤ 1 ∧ ∀ u ∈ xs, r ≤ (f u : ℝ) := by
  induction xs with
  | nil => simp [lowerFold]
  | cons u xs ih =>
    rw [show lowerFold f (u :: xs) = min (f u) (lowerFold f xs) by rfl,
      Rat.cast_min, le_min_iff, ih, List.forall_mem_cons]
    tauto

variable (i : Fin 12)

def minimumQ (c : Bool) (a b t : Observation (stripHeight i)) :=
  lowerFold (nextQ i c b t) (choices a)

theorem minimumQ_cast (c : Bool) (a b t : Observation (stripHeight i)) :
    (minimumQ i c a b t : ℝ) = minProbability (sevenStrips i).kernel c a b t := by
  have hmin := (min_bounds (sevenStrips i).kernel c a b t).2
  apply le_antisymm
  · apply Finset.le_inf'
    intro x hx
    rw [← nextQ_cast i c b t x]
    exact ((le_lowerFold (nextQ i c b t) (choices a) _).mp le_rfl).2 _
      ((index_choice a x).mpr hx)
  apply (le_lowerFold _ _ _).mpr
  refine ⟨hmin, fun u hu ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (stateIndex _).surjective u
  rw [nextQ_cast]
  exact Finset.inf'_le (nextProbability (sevenStrips i).kernel c b t)
    ((index_choice a x).mp hu)

def tripletQ (c : Bool) (a b t : Observation (stripHeight i)) : ℚ :=
  if (List.finRange (stripHeight i)).all (fun j ↦ t j == 2) then 1
  else minimumQ i c a b t

theorem tripletQ_cast (c : Bool) (a b t : Observation (stripHeight i)) :
    (tripletQ i c a b t : ℝ) = minProbability (sevenStrips i).kernel c a b t := by
  unfold tripletQ
  split
  · rename_i ht
    have he : t = fun _ ↦ 2 := by
      funext j
      exact beq_iff_eq.mp (List.all_eq_true.mp ht j (List.mem_finRange j))
    rw [he, Rat.cast_one]
    exact (min_free (sevenStrips i).kernel c a b).symm
  · exact minimumQ_cast i c a b t

def probabilityQ (c : Bool) (w : W) :=
  tripletQ i c (observe _ w 0) (observe _ w 1) (observe _ w 2)

theorem probabilityQ_pos (c : Bool) (w : W) : 0 < probabilityQ i c w := by
  rw [← Rat.cast_pos (K := ℝ), probabilityQ, tripletQ_cast]
  exact (min_bounds _ _ _ _ _).1

theorem stripLog_eq (c : Bool) (w : W) :
    exactScores sevenStrips i c w = Real.log (probabilityQ i c w) / stripHeight i := by
  rw [probabilityQ, tripletQ_cast]
  rfl

/-- Nontrivial checks of the digit order and both choices of row normalizer.
The middle column admits two states in both tests. -/
theorem probability_examples :
    probabilityQ 0 true ![0,2,2,0,0,0,1,1,0] = 24647966844870638599 / 47263045273695000000 ∧
    probabilityQ 3 false ![0,2,2,0,0,0,1,1,0] = 12514093832141449186 / 64608699999999353913 := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardSeven

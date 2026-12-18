import PEPSProofs.ReadoutDeletionEightShapeLogCheck

/-! The twelve log arguments of the first checkerboard sampling row. Bound the
signed sum by selecting the outward endpoint of each rational interval. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

def argument : Fin 12 → ℚ :=
  ![8, 4096 / 2205, 16384 / 11025, 1 / 2, 7 / 10, 3 / 10, 19 / 40, 21 / 40,
    1 + (7 / 10) * (35118 / 1000000), 1 + (3 / 4) * (35118 / 1000000), 739 / 2000, 3 / 4]

def witness : Fin 12 → ReadoutEightShapeLogWitness :=
  ![⟨3, 20794415416, 20794415417⟩,
    ⟨0, 6192833788, 6192833789⟩,
    ⟨0, 3961398275, 3961398276⟩,
    ⟨-1, -6931471806, -6931471805⟩,
    ⟨-1, -3566749440, -3566749439⟩,
    ⟨-2, -12039728044, -12039728043⟩,
    ⟨-2, -7444404750, -7444404749⟩,
    ⟨-1, -6443570164, -6443570163⟩,
    ⟨0, 242853101, 242853102⟩,
    ⟨0, 259976143, 259976144⟩,
    ⟨-2, -9956045386, -9956045385⟩,
    ⟨-1, -2876820725, -2876820724⟩]

def logTest (i : Fin 12) : Prop :=
  let x := argument i
  let w := witness i
  let r := readoutEightLogBounds x w.shift
  1 ≤ x / (2 : ℚ) ^ w.shift ∧ (w.lower : ℚ) ≤ 10000000000 * r.1 ∧
    10000000000 * r.2 ≤ (w.upper : ℚ)

abbrev LogTerm := ℤ × Fin 12

def rounded (t : LogTerm) : ℤ :=
  t.1 * (if t.1 < 0 then (witness t.2).lower else (witness t.2).upper)

def exactTerm (t : LogTerm) : ℝ :=
  (t.1 : ℝ) * (10000000000 * Real.log (argument t.2))

theorem log_interval (i : Fin 12) (h : logTest i) :
    ((witness i).lower : ℝ) ≤ 10000000000 * Real.log (argument i) ∧
    10000000000 * Real.log (argument i) ≤ ((witness i).upper : ℝ) := by
  have hr := readoutEight_logBounds_enclosed (argument i) (witness i).shift h.1
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hr.1 (by norm_num)),
    le_trans (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) ?_⟩
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2

theorem rounded_bound (t : LogTerm) (h : logTest t.2) : exactTerm t ≤ (rounded t : ℝ) := by
  have hl := log_interval t.2 h
  unfold exactTerm rounded
  split
  · rename_i ht
    push_cast
    exact mul_le_mul_of_nonpos_left hl.1 (by exact_mod_cast ht.le)
  · rename_i ht
    push_cast
    exact mul_le_mul_of_nonneg_left hl.2 (by exact_mod_cast le_of_not_gt ht)

theorem rounded_sum (ts : List LogTerm) (h : ∀ i, logTest i) :
    (ts.map exactTerm).sum ≤ ((ts.map rounded).sum : ℝ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact add_le_add (rounded_bound t (h t.2)) ih

end PEPSProofs.ReadoutBorn.CheckerboardEight

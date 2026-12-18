import PEPSProofs.ReadoutDeletionEightShapeScore

/-! The independent D = 9 profile in direct_born_profiles_data.py.
The last three log arguments are the size base, unmeasured factor and hole fugacity. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def argument : Fin 13 → ℚ :=
  ![1180314 / 1000000, 1073411 / 1180314, 9, 1032409 / 1000000,
    1013760 / 1000000, (1191177 / 1000000) / ((1032409 / 1000000) * (1013760 / 1000000)),
    1023791 / 1000000, 1101947 / 1023791, 1 + (75195 / 100000) * (35118 / 1000000),
    3695 / 10000, 976 / 1000, 700982 / 1000000, 75195 / 100000]

def witness : Fin 13 → ReadoutEightShapeLogWitness :=
  ![⟨0, 1657805047, 1657805048⟩,
    ⟨-1, -949390763, -949390762⟩,
    ⟨3, 21972245773, 21972245774⟩,
    ⟨0, 318949063, 318949064⟩,
    ⟨0, 136661907, 136661908⟩,
    ⟨0, 1293807968, 1293807969⟩,
    ⟨0, 235124042, 235124043⟩,
    ⟨0, 735662109, 735662110⟩,
    ⟨0, 260643348, 260643349⟩,
    ⟨-2, -9956045386, -9956045385⟩,
    ⟨-1, -242926926, -242926925⟩,
    ⟨-1, -3552730699, -3552730698⟩,
    ⟨-1, -2850854467, -2850854466⟩]

/-- Big-endian ternary encoding of the 22 nonzero entries of the first
potential in direct_born_profiles_data.py. Units are 10⁻⁷. -/
def potential : ℕ → ℤ
  | 18 => -192440
  | 24 => -192440
  | 112 => -4590272
  | 118 => 918047
  | 143 => 918069
  | 180 => -384880
  | 182 => -192440
  | 193 => -5894992
  | 252 => 725572
  | 255 => 1836102
  | 264 => -918069
  | 267 => -918069
  | 271 => -1836116
  | 279 => -725564
  | 337 => 2754142
  | 351 => -1643612
  | 354 => -2754142
  | 363 => -918026
  | 496 => 2948367
  | 501 => -4977030
  | 541 => 146544
  | 654 => -577363
  | _ => 0

def logTest (i : Fin 13) : Prop :=
  let x := argument i
  let w := witness i
  let r := readoutEightLogBounds x w.shift
  1 ≤ x / (2 : ℚ) ^ w.shift ∧ (w.lower : ℚ) ≤ 10000000000 * r.1 ∧
    10000000000 * r.2 ≤ (w.upper : ℚ)

theorem log_interval (i : Fin 13) (h : logTest i) :
    ((witness i).lower : ℝ) ≤ 10000000000 * Real.log (argument i) ∧
      10000000000 * Real.log (argument i) ≤ ((witness i).upper : ℝ) := by
  let x := argument i
  let w := witness i
  let r := readoutEightLogBounds x w.shift
  have hl : (w.lower : ℝ) ≤ 10000000000 * (r.1 : ℝ) := by exact_mod_cast h.2.1
  have hu : 10000000000 * (r.2 : ℝ) ≤ (w.upper : ℝ) := by exact_mod_cast h.2.2
  have hr := readoutEight_logBounds_enclosed x w.shift h.1
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left hr.1 (by norm_num)),
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans hu⟩

abbrev LogTerm := ℤ × Fin 13

/-- 64 clears 1/8 from packing and the eight orientations.
The combined coefficient of log f includes both packing inequalities. -/
def center (w : ReadoutEightWindow) : List LogTerm :=
  let n := readoutEightWindowOccupied w
  let o := readoutEightWindowOuter w
  let b := readoutEightWindowBoundary w
  let l := readoutEightWindowLeaf w
  [(32*n, 0), (16*b, 1), (-32*b, 2), (64*(n+o), 3), (32*(4*o-b), 4), (64*l, 5),
   (32*n+64*o-8*b, 6), (64*l, 7), (64*n, 8), (-64*b, 9), (-64*n, 10), (32*n-8*b, 11)]

def face (w : ReadoutEightWindow) : List LogTerm :=
  let e := readoutEightWindowOutsideEdges w
  [(-4*e, 4), (-e, 6), (-2*readoutEightWindowTurn w, 12)]

def terms (w : ReadoutEightWindow) : List LogTerm :=
  center w ++ (List.finRange 8).flatMap (fun i ↦ face (w ∘ readoutEightWindowSymmetry i))

def translate (w : ReadoutEightWindow) : ℤ :=
  8 * (205355 * readoutEightWindowTurn w -
    potential (readoutEightWordValue (readoutEightWindowLeftStrip w)) +
    potential (readoutEightWordValue (readoutEightWindowRightStrip w))) +
    4 * 3003 * readoutEightWindowOutsideEdges w

/-- Convert the dual variables and the strip potential from 10⁻⁷ to 10⁻¹⁰.
The perimeter multiplier is zero for the independent sampling row. -/
def correction (w : ReadoutEightWindow) : ℤ :=
  1000 * (64 * (-4 * 205355 * readoutEightWindowHoleFour w -
    3003 * (2 * readoutEightWindowOuter w - readoutEightWindowBoundary w)) +
    ((List.finRange 8).map (fun i ↦ translate (w ∘ readoutEightWindowSymmetry i))).sum)

def rounded (t : LogTerm) : ℤ :=
  t.1 * (if t.1 < 0 then (witness t.2).lower else (witness t.2).upper)

def exactLog (t : LogTerm) : ℝ :=
  (t.1 : ℝ) * (10000000000 * Real.log (argument t.2))

def upper (w : ReadoutEightWindow) : ℤ :=
  correction w + ((terms w).map rounded).sum

def score (w : ReadoutEightWindow) : ℝ :=
  ((correction w : ℝ) + ((terms w).map exactLog).sum) / 640000000000

def windowTest (code : ℕ) : Bool :=
  let w : ReadoutEightWindow := readoutEightWordDecode code
  !(readoutEightWindowValid w) || decide (upper w ≤ 640000)

theorem exactLog_le (t : LogTerm) (h : logTest t.2) : exactLog t ≤ (rounded t : ℝ) := by
  have hl := log_interval t.2 h
  unfold exactLog rounded
  split
  · rename_i ht
    push_cast
    exact mul_le_mul_of_nonpos_left hl.1 (by exact_mod_cast ht.le)
  · rename_i ht
    push_cast
    exact mul_le_mul_of_nonneg_left hl.2 (by exact_mod_cast le_of_not_gt ht)

theorem score_le (w : ReadoutEightWindow) (hlog : ∀ i, logTest i) (h : upper w ≤ 640000) :
    score w ≤ 1 / 1000000 := by
  have hsum (ts : List LogTerm) : (ts.map exactLog).sum ≤ ((ts.map rounded).sum : ℝ) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      exact add_le_add (exactLog_le t (hlog t.2)) ih
  have hu : (upper w : ℝ) ≤ 640000 := by exact_mod_cast h
  unfold score
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have hs := add_le_add_right (hsum (terms w)) (correction w : ℝ)
  unfold upper at hu
  rw [Int.cast_add] at hu
  linarith only [hu, hs]

end PEPSProofs.ReadoutBorn.CheckerboardNine

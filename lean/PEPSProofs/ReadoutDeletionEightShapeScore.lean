import PEPSProofs.ReadoutDeletionEightShapeLogCheck
import PEPSProofs.ReadoutDeletionEightShapeWord

/-! The local worksheet in the ordinary (D=6) shape proof. A logarithm
term is stored as a signed integer coefficient and an index in the log
table. The coefficient denominator is 192000, including the orientation
average; the rounded logs have scale (10^{10}). -/

namespace PEPSProofs.ReadoutBorn

abbrev ReadoutEightWindow := Fin 9 → Fin 3

def readoutEightWindowOccupied (w : ReadoutEightWindow) : ℤ := if w 4 = 1 then 1 else 0

def readoutEightWindowOuter (w : ReadoutEightWindow) : ℤ := if w 4 = 0 then 1 else 0

def readoutEightWindowNeighborCount (w : ReadoutEightWindow) (color : Fin 3) : ℤ :=
  (readoutEightWindowSides.countP fun i ↦ w i == color : ℕ)

def readoutEightWindowBoundary (w : ReadoutEightWindow) : ℤ :=
  readoutEightWindowOuter w * readoutEightWindowNeighborCount w 1

def readoutEightWindowLeaf (w : ReadoutEightWindow) : ℤ :=
  if readoutEightWindowNeighborCount w 2 = 3 then readoutEightWindowOuter w else 0

def readoutEightWindowHoleFour (w : ReadoutEightWindow) : ℤ :=
  if readoutEightWindowNeighborCount w 1 = 4 then readoutEightWindowOuter w else 0

/-- Euler contribution of the top-left face in one orientation. -/
def readoutEightWindowTurn (w : ReadoutEightWindow) : ℤ :=
  let occupied := ([0,1,3,4] : List (Fin 9)).countP (fun i ↦ w i == 1)
  (if occupied = 3 then 1 else 0) - (if occupied = 1 then 1 else 0) +
    2 * (if (w 0 = 1 ∧ w 1 = 0 ∧ w 3 = 0 ∧ w 4 = 1) ∨
             (w 0 = 0 ∧ w 1 = 1 ∧ w 3 = 1 ∧ w 4 = 0) then 1 else 0)

/-- Twice the local number of exterior-to-exterior edges. -/
def readoutEightWindowOutsideEdges (w : ReadoutEightWindow) : ℤ :=
  (([(0,1), (3,4), (0,3), (1,4)] : List (Fin 9 × Fin 9)).countP
    (fun (i,j) ↦ w i == 0 && w j == 0) : ℕ)

def readoutEightWindowTile22 (w : ReadoutEightWindow) : Fin 4 → Fin 3 :=
  fun i ↦ w (![0,1,3,4] i)

def readoutEightWindowTile23 (w : ReadoutEightWindow) : Fin 6 → Fin 3 :=
  fun i ↦ w (![0,1,2,3,4,5] i)

def readoutEightWindowLeftStrip (w : ReadoutEightWindow) : Fin 6 → Fin 3 :=
  fun i ↦ w (![0,1,3,4,6,7] i)

def readoutEightWindowRightStrip (w : ReadoutEightWindow) : Fin 6 → Fin 3 :=
  fun i ↦ w (![1,2,4,5,7,8] i)

private def centerTerms (w : ReadoutEightWindow) : List (ℤ × ℕ) :=
  let n := readoutEightWindowOccupied w
  let o := readoutEightWindowOuter w
  let b := readoutEightWindowBoundary w
  [(47952*n, 0), (23976*b, 1), (-95904*b, 2), (192000*(n+o), 3),
   (96000*(4*o-b), 4), (192000*readoutEightWindowLeaf w, 5),
   (78144*n, 6), (-78144*b, 7), (-192000*n, 8)]

private def faceTerms (w : ReadoutEightWindow) : List (ℤ × ℕ) :=
  [(-12000*readoutEightWindowOutsideEdges w, 4), (-2442*readoutEightWindowTurn w, 9),
   (-1248, 10 + readoutEightWordValue (readoutEightWindowTile22 w)),
   (-1540, 91 + readoutEightWordValue (readoutEightWindowTile23 w))]

def readoutEightWindowTerms (w : ReadoutEightWindow) : List (ℤ × ℕ) :=
  centerTerms w ++ (List.finRange 8).flatMap
    (fun i ↦ faceTerms (w ∘ readoutEightWindowSymmetry i))

private def faceCorrection (w : ReadoutEightWindow) : ℤ :=
  1037576 * readoutEightWindowTurn w -
    readoutEightStripPotential[readoutEightWordValue (readoutEightWindowLeftStrip w)]! +
    readoutEightStripPotential[readoutEightWordValue (readoutEightWindowRightStrip w)]!

def readoutEightWindowCorrection (w : ReadoutEightWindow) : ℤ :=
  -192000000 * 4 * 1037576 * readoutEightWindowHoleFour w +
    24000000 * ((List.finRange 8).map
      (fun i ↦ faceCorrection (w ∘ readoutEightWindowSymmetry i))).sum

def readoutEightWindowScale : ℤ := 1920000000000000

/-- Upper endpoint for a signed multiple of one rounded log entry. -/
def readoutEightWindowTermUpper (term : ℤ × ℕ) : ℤ :=
  let b := readoutEightShapeLogData[term.2]!
  term.1 * (if term.1 < 0 then b.lower else b.upper)

def readoutEightWindowUpper (w : ReadoutEightWindow) : ℤ :=
  readoutEightWindowCorrection w +
    ((readoutEightWindowTerms w).map readoutEightWindowTermUpper).sum

noncomputable def readoutEightWindowTermReal (term : ℤ × ℕ) : ℝ :=
  (term.1 : ℝ) * (10000000000 * Real.log (readoutEightShapeLogArgument term.2))

noncomputable def readoutEightWindowScore (w : ReadoutEightWindow) : ℝ :=
  ((readoutEightWindowCorrection w : ℝ) +
    ((readoutEightWindowTerms w).map readoutEightWindowTermReal).sum) /
      (readoutEightWindowScale : ℝ)

/-- Local residual used by the global shape estimate, before subtracting
the factor (log(.99)) at an occupied center. -/
noncomputable def readoutEightWindowResidual (w : ReadoutEightWindow) : ℝ :=
  readoutEightWindowScore w + if w 4 = 1 then Real.log (99 / 100) else 0

private theorem readoutEight_centerTerms_index_lt (w : ReadoutEightWindow) (t : ℤ × ℕ)
    (ht : t ∈ centerTerms w) : t.2 < 820 := by
  have h : t.2 ∈ (centerTerms w).map Prod.snd := List.mem_map_of_mem ht
  simp [centerTerms] at h
  omega

private theorem readoutEight_faceTerms_index_lt (w : ReadoutEightWindow) (t : ℤ × ℕ)
    (ht : t ∈ faceTerms w) : t.2 < 820 := by
  have h : t.2 ∈ (faceTerms w).map Prod.snd := List.mem_map_of_mem ht
  have h22 := readoutEightWordValue_lt (readoutEightWindowTile22 w)
  have h23 := readoutEightWordValue_lt (readoutEightWindowTile23 w)
  simp [faceTerms] at h
  omega

private theorem readoutEight_windowTerms_index_lt (w : ReadoutEightWindow) (t : ℤ × ℕ)
    (ht : t ∈ readoutEightWindowTerms w) : t.2 < 820 := by
  rw [readoutEightWindowTerms, List.mem_append, List.mem_flatMap] at ht
  rcases ht with h | ⟨i, _, h⟩
  · exact readoutEight_centerTerms_index_lt w t h
  · exact readoutEight_faceTerms_index_lt (w ∘ readoutEightWindowSymmetry i) t h

private theorem readoutEight_windowTermReal_le_upper (t : ℤ × ℕ)
    (h : readoutEightShapeLogWitnessCheck t.2 = true) :
    readoutEightWindowTermReal t ≤ (readoutEightWindowTermUpper t : ℝ) := by
  have hLog := readoutEight_shapeLogWitness_sound h
  unfold readoutEightWindowTermReal readoutEightWindowTermUpper
  split
  · rename_i hneg
    push_cast
    exact mul_le_mul_of_nonpos_left hLog.1 (by exact_mod_cast hneg.le)
  · rename_i hnonneg
    push_cast
    exact mul_le_mul_of_nonneg_left hLog.2 (by exact_mod_cast le_of_not_gt hnonneg)

private theorem readoutEight_windowTermReal_sum_le_upper (terms : List (ℤ × ℕ))
    (h : ∀ t ∈ terms, readoutEightShapeLogWitnessCheck t.2 = true) :
    (terms.map readoutEightWindowTermReal).sum ≤
      ((terms.map readoutEightWindowTermUpper).sum : ℝ) := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact add_le_add (readoutEight_windowTermReal_le_upper t (h t (by simp)))
      (ih fun a ha ↦ h a (List.mem_cons_of_mem t ha))

/-- The finite integer check supplies the local real inequality, once its
logarithm table has been kernel-checked. -/
theorem readoutEight_windowResidual_le_of_checked
    (w : ReadoutEightWindow)
    (hLog : ∀ i < 820, readoutEightShapeLogWitnessCheck i = true)
    (hUpper : readoutEightWindowUpper w ≤ 1920000000) :
    readoutEightWindowResidual w ≤
      (if w 4 = 1 then Real.log (99 / 100) else 0) + 1 / 1000000 := by
  have hTerms := readoutEight_windowTermReal_sum_le_upper (readoutEightWindowTerms w)
    (fun t ht ↦ hLog t.2 (readoutEight_windowTerms_index_lt w t ht))
  have hInt : (readoutEightWindowUpper w : ℝ) ≤ 1920000000 := by exact_mod_cast hUpper
  have hScore : readoutEightWindowScore w ≤ 1 / 1000000 := by
    unfold readoutEightWindowScore
    apply (div_le_iff₀ (by norm_num [readoutEightWindowScale])).2
    norm_num [readoutEightWindowScale]
    exact (add_le_add_right hTerms _).trans (by simpa only [readoutEightWindowUpper, Int.cast_add] using hInt)
  unfold readoutEightWindowResidual
  linarith

/-- The integer check skips patterns that cannot arise from a shape. -/
def readoutEightWindowCheck (code : ℕ) : Bool :=
  let w : ReadoutEightWindow := readoutEightWordDecode code
  !(readoutEightWindowValid w) || decide (readoutEightWindowUpper w ≤ 1920000000)

end PEPSProofs.ReadoutBorn

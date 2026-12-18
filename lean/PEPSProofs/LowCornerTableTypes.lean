import PEPSProofs.LowCornerTypes
import Mathlib.Data.Multiset.Antidiagonal

/-! Rational certificate for the normalized frontier step.

A selected vertex has grade 2, 3, or 4 if it has that many deleted
neighbors. With one deleted neighbor it has grade 1 when a fresh neighbor
touches the old cut and 0 otherwise. A leg code in 0..4 describes a new
endpoint by its child grade. Codes 5..7 describe an already selected
neighbor by four plus its old grade. The use of multisets keeps all
multiplicities in the two branch sums. -/

namespace PEPSProofs.LowCorner

open UniformFrontier (haar)

abbrev Grades := Multiset ℕ

def tilt (D t : ℕ) : ℚ :=
  if D = 3 then
    [1200, 1160, 1080, 1045, 1021][t]?.getD 1000 / (1000 : ℚ)
  else [1400, 1400, 1300, 1200, 1100][t]?.getD 1000 / (1000 : ℚ)

def largeWeight (D : ℕ) (m : Grades) : ℚ := (m.map (tilt D)).prod

/-- Weights in thousandths for up to three endpoints at bond dimension 3. -/
def small (k : ℕ) : ℕ :=
  if k < 84 then
    if k < 21 then
      if k < 8 then
        if k < 4 then
          if k = 1 then 978 else   -- [0]
          if k = 2 then 1360 else   -- [0, 0]
          if k = 3 then 1713 else   -- [0, 0, 0]
          0
        else
          if k = 4 then 498 else   -- [1]
          if k = 5 then 1005 else   -- [0, 1]
          if k = 6 then 1419 else   -- [0, 0, 1]
          0
      else
        if k < 16 then
          if k = 8 then 1005 else   -- [1, 1]
          if k = 9 then 1419 else   -- [0, 1, 1]
          if k = 12 then 1367 else   -- [1, 1, 1]
          0
        else
          if k < 18 then
            if k = 16 then 490 else   -- [2]
            if k = 17 then 905 else   -- [0, 2]
            0
          else
            if k = 18 then 1232 else   -- [0, 0, 2]
            if k = 20 then 830 else   -- [1, 2]
            0
    else
      if k < 65 then
        if k < 33 then
          if k = 21 then 1170 else   -- [0, 1, 2]
          if k = 24 then 1136 else   -- [1, 1, 2]
          if k = 32 then 708 else   -- [2, 2]
          0
        else
          if k < 48 then
            if k = 33 then 1036 else   -- [0, 2, 2]
            if k = 36 then 1000 else   -- [1, 2, 2]
            0
          else
            if k = 48 then 906 else   -- [2, 2, 2]
            if k = 64 then 300 else   -- [3]
            0
      else
        if k < 69 then
          if k = 65 then 861 else   -- [0, 3]
          if k = 66 then 1202 else   -- [0, 0, 3]
          if k = 68 then 689 else   -- [1, 3]
          0
        else
          if k < 80 then
            if k = 69 then 1075 else   -- [0, 1, 3]
            if k = 72 then 1050 else   -- [1, 1, 3]
            0
          else
            if k = 80 then 600 else   -- [2, 3]
            if k = 81 then 922 else   -- [0, 2, 3]
            0
  else
    if k < 273 then
      if k < 256 then
        if k < 129 then
          if k = 84 then 873 else   -- [1, 2, 3]
          if k = 96 then 762 else   -- [2, 2, 3]
          if k = 128 then 462 else   -- [3, 3]
          0
        else
          if k < 144 then
            if k = 129 then 1068 else   -- [0, 3, 3]
            if k = 132 then 780 else   -- [1, 3, 3]
            0
          else
            if k = 144 then 661 else   -- [2, 3, 3]
            if k = 192 then 565 else   -- [3, 3, 3]
            0
      else
        if k < 260 then
          if k = 256 then 300 else   -- [4]
          if k = 257 then 998 else   -- [0, 4]
          if k = 258 then 1388 else   -- [0, 0, 4]
          0
        else
          if k < 264 then
            if k = 260 then 509 else   -- [1, 4]
            if k = 261 then 1026 else   -- [0, 1, 4]
            0
          else
            if k = 264 then 1026 else   -- [1, 1, 4]
            if k = 272 then 500 else   -- [2, 4]
            0
    else
      if k < 384 then
        if k < 320 then
          if k = 273 then 924 else   -- [0, 2, 4]
          if k = 276 then 847 else   -- [1, 2, 4]
          if k = 288 then 723 else   -- [2, 2, 4]
          0
        else
          if k < 324 then
            if k = 320 then 307 else   -- [3, 4]
            if k = 321 then 879 else   -- [0, 3, 4]
            0
          else
            if k = 324 then 704 else   -- [1, 3, 4]
            if k = 336 then 613 else   -- [2, 3, 4]
            0
      else
        if k < 516 then
          if k = 384 then 472 else   -- [3, 3, 4]
          if k = 512 then 307 else   -- [4, 4]
          if k = 513 then 1019 else   -- [0, 4, 4]
          0
        else
          if k < 576 then
            if k = 516 then 520 else   -- [1, 4, 4]
            if k = 528 then 511 else   -- [2, 4, 4]
            0
          else
            if k = 576 then 314 else   -- [3, 4, 4]
            if k = 768 then 314 else   -- [4, 4, 4]
            0

/-- Base-four digits count grades without a carry at sizes at most three. -/
def tableKey (m : Grades) : ℕ := (m.map fun t ↦ 4 ^ t).sum

def factor (D : ℕ) (m : Grades) : ℚ :=
  if m.card ≤ (if D = 3 then 3 else 0) then (small (tableKey m) : ℚ) / 1000 else largeWeight D m

/-- Multisets of exactly `n` grades at most `b`, largest first. -/
def bags : ℕ → ℕ → List Grades
  | 0, _ => [0]
  | n + 1, b => (List.range (b + 1)).flatMap fun t ↦ (bags n t).map (Multiset.cons t)

def shorter (n b : ℕ) : List Grades := (List.range n).flatMap fun k ↦ bags k b

def cutCount (t : ℕ) : ℕ := max 1 t

def nextGrade (a : ℕ) : ℕ := if 4 < a then a - 4 + 1 else a

def oldGrades (a : Grades) : Grades := (a.filter (4 < ·)).map (· - 4)

def quota (D : ℕ) (a : Grades) : ℕ := (if D = 3 then 3 else 0) - (oldGrades a).card

/-- In the tail, cancel all remote spectator tilts. Otherwise retain
their actual grades `b` and consult the small table when appropriate. -/
def cap (D : ℕ) (tail : Bool) (b m : Grades) : ℚ :=
  if tail then largeWeight D m else factor D (m + b)

def lower (D t : ℕ) (tail : Bool) (a : Grades) : ℚ :=
  if tail then tilt D t ^ quota D a else 1

def haarStep (D p h : ℕ) (selected : Bool) : ℚ :=
  let k := (p : ℚ) * D ^ h
  (if selected then (D : ℚ) ^ 2 - 1 else (D : ℚ)) * (k ^ 2 - 1) / (((D : ℚ) * k) ^ 2 - 1)

def legCost (D p : ℕ) (keep selected : Bool) (z : ℕ) : ℚ :=
  if keep ∧ 4 < z then haarStep D p (z - 4) selected
  else if selected then haar D p 1 (nextGrade z - 1) else 1

/-- `q` lists the omitted legs and `j` the newly selected legs. -/
def branchFactor (D : ℕ) (tail keep : Bool) (b q j : Grades) : ℚ :=
  if keep then cap D tail b ((q.filter (4 < ·)).map nextGrade + j.map nextGrade)
  else factor D (j.map nextGrade)

def term (D p : ℕ) (tail keep : Bool) (b q j : Grades) : ℚ :=
  (q.map (legCost D p keep false)).prod * (j.map (legCost D p keep true)).prod *
    branchFactor D tail keep b q j

def price (D p t : ℕ) (tail keep : Bool) (a b : Grades) : ℚ :=
  (a.antidiagonal.map fun z ↦
    mass D p (cutCount t) z.2.card * term D p tail keep b z.1 z.2).sum

def rows (D p t : ℕ) : ℚ := (p : ℚ) * D ^ cutCount t

def matrixCoeff (k : ℚ) : ℚ := 1 - 1 / k ^ 2
def scalarCoeff (k : ℚ) : ℚ := (1 + 2 / k) / k
def mixedCoeff (k : ℚ) : ℚ := 7 * matrixCoeff k / (3 * k)

def fits (t : ℕ) (a : Grades) : Prop :=
  a.count 0 ≤ (if t ≤ 1 then 1 else 0) ∧ (t = 1 → ∃ z ∈ a.toFinset, 2 ≤ z)

instance (t : ℕ) (a : Grades) : Decidable (fits t a) := by unfold fits; infer_instance

def legLimit (t : ℕ) : ℕ := if t = 0 then 1 else min 7 (4 + t)

/-- A nonnegative slack permits squaring the one radical exactly. -/
def contactCheck (D p t : ℕ) (tail : Bool) (a b : Grades) : Prop :=
  let k := rows D p t
  let v := price D p t tail true a b
  let u := price D p t tail false a b / lower D t tail a
  let slack := rate * cap D tail b (t ::ₘ oldGrades a) - matrixCoeff k * v - scalarCoeff k * u
  0 ≤ slack ∧ mixedCoeff k ^ 2 * (v * u) ≤ slack ^ 2

instance (D p t : ℕ) (tail : Bool) (a b : Grades) :
    Decidable (contactCheck D p t tail a b) := by unfold contactCheck; infer_instance

def checkAt (D p t : ℕ) (a : Grades) : Bool :=
  if fits t a then
    decide (contactCheck D p t true a 0) &&
      (shorter (quota D a) t).all fun b ↦ decide (contactCheck D p t false a b)
  else true

def checkGrade (D p t : ℕ) : Bool :=
  (bags (4 - cutCount t) (legLimit t)).all (checkAt D p t)

end PEPSProofs.LowCorner

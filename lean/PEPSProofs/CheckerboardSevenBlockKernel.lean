import Lean
import Mathlib.Data.List.Forall2
import PEPSProofs.ReadoutWickEightLengthLookupData

/-! Integer evaluation of short D = 7 spin blocks. Keep the arithmetic separate
from the sampling proof so independent blocks can be checked in parallel. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

/-- Pack each group of 24 three-bit Cayley lengths at its prefix index.
The resulting numeral is checked against all 4096 buckets in the soundness proof. -/
def packedData : ℕ := by
  run_tac
    let mut n := 0
    let mut offset := 0
    for a in wickEightLengthBucketData do
      for b in a do
        for c in b do
          for x in c do
            n := n + (x <<< offset)
            offset := offset + 72
    Lean.Elab.Tactic.closeMainGoal `packedData (Lean.mkNatLit n)

def smallDigit (p i : ℕ) := Nat.mod (Nat.shiftRight p (Nat.mul 3 (Nat.sub 7 i))) 8
def imgCode (l r i : ℕ) := smallDigit l (smallDigit r i)
def ordCode (a b : ℕ) : ℕ := Nat.sub 1 (Nat.sub 1 (Nat.sub a b))

def fastCayley (l r : ℕ) : ℕ :=
  let a := imgCode l r 4
  let b := imgCode l r 5
  let c := imgCode l r 6
  let d := imgCode l r 7
  let p := Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (imgCode l r 0))
    (imgCode l r 1))) (imgCode l r 2))) (imgCode l r 3)
  let rank := Nat.add (Nat.add
    (Nat.mul 6 (Nat.add (Nat.add (ordCode a b) (ordCode a c)) (ordCode a d)))
    (Nat.mul 2 (Nat.add (ordCode b c) (ordCode b d)))) (ordCode c d)
  Nat.mod (Nat.shiftRight (Nat.mod (Nat.shiftRight packedData (Nat.mul 72 p))
    4722366482869645213696) (Nat.mul 3 rank)) 8

def sectorDist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Sum the sixteen absolute Möbius coefficients with one read per free numerator. -/
def fastSectorTotal (v : ℕ → ℕ) : ℕ :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let i := v 8
  let j := v 9
  let k := v 10
  let l := v 11
  let m := v 12
  let n := v 13
  let o := v 14
  let p := v 15
  a +
  sectorDist b a +
  sectorDist c a +
  sectorDist (a + d) (b + c) +
  sectorDist e a +
  sectorDist (a + f) (b + e) +
  sectorDist (a + g) (c + e) +
  sectorDist (b + c + e + h) (a + d + f + g) +
  sectorDist i a +
  sectorDist (a + j) (b + i) +
  sectorDist (a + k) (c + i) +
  sectorDist (b + c + i + l) (a + d + j + k) +
  sectorDist (a + m) (e + i) +
  sectorDist (b + e + i + n) (a + f + j + m) +
  sectorDist (c + e + i + o) (a + g + k + m) +
  sectorDist (a + d + f + g + j + k + m + p) (b + c + e + h + i + l + n + o)

/-- Use the packed 72-bit buckets for relative Cayley lengths. -/
def slotNumerator (l r i : ℕ) : ℕ :=
  let s := Nat.mul 27 i
  let len := Nat.add 3 s
  let code := Nat.add 6 s
  let distance := fastCayley (Nat.mod (Nat.shiftRight l code) 16777216)
      (Nat.mod (Nat.shiftRight r code) 16777216)
  let e := Nat.sub (Nat.add (Nat.add 14 (Nat.mod (Nat.shiftRight l len) 8))
    (Nat.mod (Nat.shiftRight r len) 8)) (Nat.add (Nat.add (Nat.mod l 8) (Nat.mod r 8)) distance)
  Nat.pow 7 e

/-- Evaluate the sixteen alternating sums without building a vector in each term. -/
def blockKernel (l r : ℕ) : ℕ := fastSectorTotal (slotNumerator l r)

def firstSum (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => Nat.add (blockKernel l r) (firstSum l rs)

def squareSum (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.pow (blockKernel l r) 2) (squareSum l rs)

/-- A short block is checked as a single pair of natural numbers. -/
def blockMoments (l : ℕ) (cs : List ℕ) : ℕ × ℕ :=
  (firstSum l cs, squareSum l cs)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

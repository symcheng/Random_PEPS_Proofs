import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

/-! Rational comparisons for the D=6 Wishart dimer certificate. They
evaluate the degree-20 partition sums and round the Cauchy–Schwarz
remainders up using integer square roots. -/

namespace PEPSProofs.ReadoutBorn

namespace EightDimerCertificate

def rising (a k : ℕ) : ℕ := ((List.range k).map fun i ↦ a + i).prod

def falling (a k : ℕ) : ℕ := ((List.range k).map fun i ↦ a - i).prod

/-- Partitions with a prescribed number of rows, padded by zeros. -/
def partitions (rows n upper : ℕ) : List (List ℕ) :=
  match rows with
  | 0 => if n = 0 then [[]] else []
  | rows + 1 =>
    (List.range (min n upper + 1)).flatMap fun k ↦
      if n - k ≤ rows * k then (partitions rows (n - k) k).map (k :: ·) else []

def radial (a t : ℕ) : ℚ := ((a ^ t : ℕ) : ℚ) / (falling (a - 1) t : ℚ)

def vandermonde (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 1
  | x :: xs => ((xs.map fun y ↦ x - y).prod) * vandermonde xs

def dimensionProduct (a b n : ℕ) (part : List ℕ) : ℕ :=
  let shifts := part.zipIdx.map fun (l, i) ↦ l + 5 - i
  let vand := vandermonde shifts
  let unitary := vand / 34560
  let symmetric := (n.factorial * vand) / (shifts.map Nat.factorial).prod
  let contents := part.zipIdx.map fun (l, i) ↦ rising (a - i) l * rising (b - i) l
  unitary * symmetric * contents.prod

def angularMoment (a b n : ℕ) : ℚ :=
  (((partitions 6 n n).map (dimensionProduct a b n)).sum : ℚ) /
    ((rising (6 * a) n * rising (6 * b) n : ℕ) : ℚ)

def centralMoment (m : ℕ) (moments : Array ℚ) : ℚ :=
  ((List.range (m + 1)).map fun j ↦ (Nat.choose m j : ℚ) * (-6 : ℚ) ^ j * moments[j]!).sum

def sqrtUpper (x : ℚ) : ℚ :=
  let scale := 10 ^ (30 : ℕ)
  ((Nat.sqrt (x.num.toNat * scale ^ 2 / x.den) + 1 : ℕ) : ℚ) / (scale : ℚ)

def pairUpper (a b t : ℕ) : ℚ :=
  let moments := ((List.range 21).map (angularMoment a b)).toArray
  let central := fun m ↦ centralMoment m moments
  let polynomial := ((List.range 10).map fun j ↦ (Nat.choose (t + j - 1) j : ℚ) * central j).sum
  let correction := ((List.range t).map fun j ↦
    let k := 2 * (t - j)
    let beta : ℚ := (falling (6 * b - 1) k : ℚ) / ((6 ^ k * falling (b - 1) k : ℕ) : ℚ)
    (Nat.choose (9 + j) j : ℚ) * sqrtUpper (central 20 * beta)).sum
  radial (6 * a) t * radial (6 * b) t * (polynomial + correction)

def tariffFourth (i j : ℕ) : ℚ :=
  (((5273 / 5000 : ℚ) ^ 2) / (41 / 40) ^ (i + j - 3) * (41 / 40) ^ (3 - (i + j))) ^ 4

def interpolatedFourth (i j : ℕ) : ℚ :=
  let a := 2 * 6 ^ i
  let b := 2 * 6 ^ j
  pairUpper a b 2 * pairUpper a b 3 ^ 2

set_option maxHeartbeats 0 in
/-- Exact rational comparisons for the six ordered closed-leg counts
of an adjacent pair. -/
theorem tariff_certified (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) :
    interpolatedFourth i j < tariffFourth i j := by
  have hi' : i ≤ 3 := hij.trans hj
  have hj' : 1 ≤ j := hi.trans hij
  interval_cases i <;> interval_cases j <;> first | omega | decide +kernel

end EightDimerCertificate

end PEPSProofs.ReadoutBorn

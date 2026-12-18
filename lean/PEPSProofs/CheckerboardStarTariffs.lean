import Mathlib.Tactic

/-! Exact rational tariffs for the eight-star checkerboard comparison.
The local rows and upward rounding follow the manuscript's arithmetic
certificate. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

/-- Upward square-root approximation on the finer tariff grid. -/
def rootUpper (x : ℚ) : ℚ :=
  let scale : ℚ := 10 ^ (15 : ℕ)
  let y := x * scale ^ 2
  let k := (⌊y⌋₊ : ℕ).sqrt
  if y ≤ (k : ℚ) ^ 2 then (k : ℚ) / scale else ((k : ℚ) + 1) / scale

theorem rootUpper_nonneg (x : ℚ) : 0 ≤ rootUpper x := by
  simp only [rootUpper]
  split <;> positivity

theorem le_rootUpper_sq (x : ℚ) : x ≤ rootUpper x ^ 2 := by
  let scale : ℚ := 10 ^ (15 : ℕ)
  let y := x * scale ^ 2
  let k := (⌊y⌋₊ : ℕ).sqrt
  have hs : (0 : ℚ) < scale := by positivity
  have hceil : y ≤ ((k : ℚ) + 1) ^ 2 := by
    have hh : (⌊y⌋₊ : ℕ) + 1 ≤ (k + 1) ^ 2 := by
      simpa only [pow_two, Nat.succ_eq_add_one, k] using
        Nat.add_one_le_of_lt (Nat.lt_succ_sqrt ⌊y⌋₊)
    have hk : (⌊y⌋₊ : ℚ) + 1 ≤ ((k : ℚ) + 1) ^ 2 := by exact_mod_cast hh
    exact (Nat.lt_floor_add_one y).le.trans hk
  unfold rootUpper
  change x ≤ (if y ≤ (k : ℚ) ^ 2 then (k : ℚ) / scale else ((k : ℚ) + 1) / scale) ^ 2
  split <;> rename_i h
  · rw [div_pow, le_div_iff₀ (pow_pos hs 2)]
    exact h
  · rw [div_pow, le_div_iff₀ (pow_pos hs 2)]
    exact hceil

def grid : ℕ := 10 ^ 10

/-- The integer grid input used by the recursive checker. -/
def roundUp (x : ℚ) : ℕ := ⌈x * (grid : ℚ)⌉₊

def roundDown (x : ℚ) : ℕ := ⌊x * (grid : ℚ)⌋₊

def gridValue (n : ℕ) : ℚ := (n : ℚ) / grid

theorem le_gridValue_roundUp (x : ℚ) : x ≤ gridValue (roundUp x) := by
  unfold gridValue roundUp
  exact (le_div_iff₀ (by unfold grid; positivity)).mpr (Nat.le_ceil _)

theorem gridValue_roundDown_le {x : ℚ} (hx : 0 ≤ x) : gridValue (roundDown x) ≤ x := by
  unfold gridValue roundDown
  exact (div_le_iff₀ (by unfold grid; positivity)).mpr (Nat.floor_le (mul_nonneg hx (by positivity)))

def physicalRows (black : Bool) : ℕ := if black then 1 else 2

/-- General white and black endpoint weights in the published table. -/
def weight (black : Bool) (o c : ℕ) : ℚ :=
  if o = 0 then 1 else
    let i := (#[0, 0, 4, 7, 9] : Array ℕ)[o]?.getD 0 + c
    let row := if black then #[8778281, 1528139, 266021, 46310, 8914147, 1551792, 270139,
      9052117, 1575810, 9192224] else #[7466411, 999720, 152175, 23164, 5831699, 887687,
      135122, 5178173, 788209, 4597884]
    ((row : Array ℕ)[i]?.getD 0 : ℚ) / 10 ^ (7 : ℕ)

def rows (black : Bool) (o c : ℕ) : ℕ := physicalRows black * 6 ^ (o + c)

def haar (black : Bool) (o c : ℕ) : ℚ :=
  if o = 0 then 1 else
    ((physicalRows black * 6 ^ c * 35 ^ o : ℕ) : ℚ) / (rows black o c ^ 2 - 1 : ℕ)

def inverseSecond (k : ℕ) : ℚ := (k : ℚ) ^ 2 / ((k - 1) * (k - 2) : ℕ)

def matrixPrice (black : Bool) (o c : ℕ) : ℚ :=
  if black && (o == 1) && (c == 0) then 1076 / 1000 else
    let k := rows black o c
    let k₀ := rows false o c
    rootUpper (inverseSecond k * inverseSecond k₀) * (35 / 36 : ℚ) ^ o /
      (physicalRows black * 6 ^ c : ℕ)

def scalarPrice (black : Bool) (o c : ℕ) : ℚ :=
  if black && (o == 1) && (c == 0) then 210 / 1000 else
    let k := rows black o c
    let k₀ := rows false o c
    rootUpper (inverseSecond k * inverseSecond k₀ * (1 + 2 / (k : ℚ)) * (1 + 2 / (k₀ : ℚ))) *
      haar black o c / (k : ℚ)

def crossPrice (black : Bool) (o c : ℕ) : ℚ :=
  let A := matrixPrice black o c
  let B := scalarPrice black o c
  min (2 * rootUpper (A * B)) ((15 / (2 * (rows black o c : ℚ))) * A)

def signedPrice (black : Bool) (o c : ℕ) : ℚ :=
  if o = 1 ∧ c = 0 then (if black then 291 / 250 else 931 / 1287) else
    let k := rows black o c
    matrixPrice black o c * (1 + 3 / ((k : ℚ) + 1)) +
      scalarPrice black o c * (1 - 1 / (k : ℚ))

def detached (black : Bool) (o c : ℕ) : ℚ :=
  haar black o c * (1 - 1 / (rows black o c : ℚ))

structure Tariff where
  weight : ℚ
  haar : ℚ
  detached : ℚ
  matrix : ℚ
  scalar : ℚ
  cross : ℚ
  signed : ℚ

def rationalTariff (black : Bool) (o c : ℕ) : Tariff :=
  ⟨weight black o c, haar black o c, detached black o c, matrixPrice black o c,
    scalarPrice black o c, crossPrice black o c, signedPrice black o c⟩

/-- Exactly the upward-rounded tariffs passed to the integer verifier. -/
def gridTariff (black : Bool) (o c : ℕ) : Tariff :=
  let r := rationalTariff black o c
  let up (x : ℚ) := gridValue (roundUp x)
  ⟨up r.weight, up r.haar, up r.detached, up r.matrix, up r.scalar, up r.cross, up r.signed⟩

def starArity (shape : Fin 4) : ℕ := (#[1, 2, 2, 3] : Array ℕ)[shape.val]?.getD 0

def starPrice (black : Bool) (shape : Fin 4) : ℚ :=
  let coefficients : Array ℕ := if black then #[424, 1402, 1424, 1460] else #[771, 1072, 1214, 806]
  (coefficients[shape.val]?.getD 0 : ℚ) / 20000 * weight black 1 0 ^ starArity shape

def mixedFactor (b : ℕ) : ℚ :=
  ((#[100, 113, 128, 145] : Array ℕ)[b]?.getD 0 : ℚ) / 100

private def gridWeight (black : Bool) (o c : ℕ) : ℚ :=
  if o = 0 then 1 else (gridTariff black o c).weight

/-- Worst white-neighbor weight ratio after exposing one new leg. -/
def whiteGrowth : ℚ :=
  ((List.range 4).flatMap fun o ↦
    (List.range (4 - o)).map fun c ↦
      (gridWeight false o (c + 1) / 6 + gridWeight false (o + 1) c) / gridWeight false o c).foldl max 0

/-- Worst ratio of the Haar factor to the weight of an existing black spectator. -/
def blackSpectatorRatio : ℚ :=
  ((List.range 4).map fun c ↦ ((gridTariff true 1 c).haar / (gridTariff true 1 c).weight)).foldl max 0

private def maxWhiteStar (j : ℕ) : ℚ :=
  ((List.finRange 4).map fun shape ↦ if starArity shape = j then starPrice false shape else 0).foldl max 0

/-- Total charge of all nonempty scalar children at a black endpoint. -/
def exposedWhiteSignal (i : ℕ) : ℚ :=
  ((List.range i).map fun j ↦ Nat.choose i (j + 1) *
    maxWhiteStar (j + 1) / (6 : ℚ) ^ (i - (j + 1))).foldl (· + ·) 0

def mixedStepCharge (b c : ℕ) : ℚ :=
  let z := gridTariff true 1 c
  let i := 3 - c
  if i = 0 then z.detached * mixedFactor (b - 1) / z.weight else
    let v := whiteGrowth ^ i * mixedFactor (b - 1) / z.weight
    let u := blackSpectatorRatio ^ (b - 1) * exposedWhiteSignal i / z.weight
    z.matrix * v + z.scalar * u + z.cross * rootUpper (v * u)

/-- Removing an unmeasured black site uses the ordinary two-row law, whose
six relevant tariffs are dominated by the black table. -/
theorem ordinaryLeBlack : ∀ i c : Fin 4, i.val + 1 + c.val ≤ 4 →
    let a := gridTariff false (i.val + 1) c.val
    let b := gridTariff true (i.val + 1) c.val
    a.haar ≤ b.haar ∧ a.detached ≤ b.detached ∧ a.matrix ≤ b.matrix ∧
      a.scalar ≤ b.scalar ∧ a.cross ≤ b.cross ∧ a.signed ≤ b.signed := by
  decide +kernel

/-- Each tariff needed by the recursion remains valid when prior
unselected deleted neighbors are forgotten and their legs are traced. -/
theorem dropTracedLegs : ∀ (black : Bool) (i c t : Fin 4), i.val + 1 + c.val ≤ 4 → t < c →
    let current := gridTariff black (i.val + 1) c.val
    let relaxed := gridTariff black (i.val + 1) t.val
    let f := (6 : ℚ) ^ (c.val - t.val)
    current.weight ≤ relaxed.weight ∧ current.haar ≤ relaxed.haar ∧
      (if i.val + 1 + c.val < 4 then
        current.matrix * f ≤ relaxed.matrix ∧ current.scalar * f ≤ relaxed.scalar ∧
          current.cross * f ≤ relaxed.cross ∧ current.signed * f ≤ relaxed.signed
      else current.detached * f ≤ relaxed.matrix) := by
  decide +kernel

theorem whiteHaarLeWeight : ∀ i c : Fin 4, i.val + 1 + c.val ≤ 4 →
    (gridTariff false (i.val + 1) c.val).haar ≤ (gridTariff false (i.val + 1) c.val).weight := by
  decide +kernel

/-- All twelve black-priority stopping comparisons, including detached
sites, at the exact manuscript factor .995. -/
theorem mixedStepCertificate : ∀ (b : Fin 3) (c : Fin 4),
    mixedStepCharge (b.val + 1) c.val ≤ (995 / 1000 : ℚ) * mixedFactor (b.val + 1) := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardStar

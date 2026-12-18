module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sym
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The finite part of the proof of `fd:thm:fivefull`, at `D = 5`, `p = 2`.
The site estimates leading to these charges are separate analytic inputs. -/

@[expose] public section

namespace PEPSProofs.FrontierFive

abbrev Profile := ℕ × ℕ

/-- The selected and separately traced leg counts of the site being deleted. -/
def rootTypes : Finset Profile :=
  (((Finset.range 5) ×ˢ (Finset.range 5)).filter fun t ↦ 0 < t.1 ∧ t.1 + t.2 ≤ 4)

def fresh (root : Profile) : ℕ := 4 - root.1 - root.2

/-- Input neighbors each leave one of their four legs for the wire to the root. -/
def neighborTypes (root : Profile) : Finset Profile :=
  ((Finset.range (root.1 + 1)) ×ˢ (Finset.range 4)).filter fun t ↦ t.1 + t.2 ≤ 3

def weight (s c : ℕ) : ℚ :=
  match s, c with
  | 1, 0 => 581 / 1000
  | 1, 1 => 1151 / 10000
  | 1, 2 => 23 / 1000
  | 1, 3 => 46 / 10000
  | 2, 0 => 5052 / 10000
  | 2, 1 => 994 / 10000
  | 2, 2 => 195 / 10000
  | 3, 0 => 4725 / 10000
  | 3, 1 => 935 / 10000
  | 4, 0 => 4488 / 10000
  | _, _ => 1

def haar (s c : ℕ) : ℚ :=
  let a := (2 : ℚ) * 5 ^ c
  let k := a * 5 ^ s
  a * 24 ^ s / (k ^ 2 - 1)

def inverseSecond (k : ℚ) : ℚ := k ^ 2 / ((k - 1) * (k - 2))

def matrixCharge (s c : ℕ) : ℚ :=
  let a := (2 : ℚ) * 5 ^ c
  inverseSecond (a * 5 ^ s) * (1 - 1 / 25) ^ s / a

def scalarCharge (s c : ℕ) : ℚ :=
  let k := (2 : ℚ) * 5 ^ c * 5 ^ s
  inverseSecond k * (1 + 2 / k) * haar s c / k

def distantFactor (s : ℕ) : ℚ :=
  ((rootTypes.filter fun t ↦ t.1 ≤ s).val.map
    fun t ↦ haar t.1 t.2 / weight t.1 t.2).fold max 0

/-- A distant spectator factor is needed only if no input neighbor is a spectator. -/
def spectatorCases (neighbors : Multiset Profile) : Finset Bool :=
  if (neighbors.filter fun t ↦ 0 < t.1).card = 0 then {false, true} else {false}

def matrixTerm (root : Profile) (neighbors : Multiset Profile) (other : Bool) : ℚ :=
  let input := (neighbors.map fun t ↦
    (weight t.1 (t.2 + 1) / 5 + weight (t.1 + 1) t.2) / weight t.1 t.2).prod
  let empty := !other && (neighbors.filter fun t ↦ 0 < t.1).card == 0
  matrixCharge root.1 root.2 * (input - if empty then 1 / 5 ^ fresh root else 0)

def scalarTerm (root : Profile) (neighbors : Multiset Profile) (other : Bool) : ℚ :=
  let input := (neighbors.map fun t ↦ 1 / 5 + weight 1 (t.1 + t.2)).prod - 1 / 5 ^ fresh root
  let adjacent := ((neighbors.filter fun t ↦ 0 < t.1).map
    fun t ↦ haar t.1 t.2 / weight t.1 t.2).prod
  scalarCharge root.1 root.2 * input * adjacent * (if other then distantFactor root.1 else 1)

def limit (t : Profile) : ℚ := (49 / 50) * weight t.1 t.2

/-- Rational form of `(√x + √y)^2 ≤ upper` for nonnegative charges. -/
abbrev SqRootBound (x y upper : ℚ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ upper - x - y ∧ 4 * x * y ≤ (upper - x - y) ^ 2

set_option maxRecDepth 20000 in
theorem initial_weight (root : Profile) (h : root ∈ rootTypes) :
    haar root.1 root.2 ≤ weight root.1 root.2 := by
  have checked : ∀ t ∈ rootTypes, haar t.1 t.2 ≤ weight t.1 t.2 := by
    decide +kernel
  exact checked root h

set_option maxRecDepth 20000 in
theorem detached_bound (root : Profile) (hr : root ∈ rootTypes) (hi : fresh root = 0) :
    haar root.1 root.2 ≤ limit root := by
  have checked : ∀ t ∈ rootTypes.filter (fun t ↦ fresh t = 0), haar t.1 t.2 ≤ limit t := by
    decide +kernel
  exact checked root (Finset.mem_filter.mpr ⟨hr, hi⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem contact_certificate (root : Profile) (hr : root ∈ rootTypes) (hi : 0 < fresh root)
    (neighbors : Sym Profile (fresh root)) (hn : ∀ t ∈ neighbors, t ∈ neighborTypes root)
    (other : Bool) (ho : other ∈ spectatorCases neighbors.val) :
    SqRootBound (matrixTerm root neighbors.val other) (scalarTerm root neighbors.val other)
      (limit root) := by
  have checked : ∀ t ∈ rootTypes.filter (fun t ↦ 0 < fresh t),
      ∀ ns ∈ (neighborTypes t).sym (fresh t), ∀ b ∈ spectatorCases ns.val,
      SqRootBound (matrixTerm t ns.val b) (scalarTerm t ns.val b) (limit t) := by
    decide +kernel
  exact checked root (Finset.mem_filter.mpr ⟨hr, hi⟩) neighbors (Finset.mem_sym_iff.mpr hn) other ho

set_option maxRecDepth 20000 in
/-- Verify exact coverage of the manuscript's contact and detached cases. -/
theorem coverage :
    (∑ t ∈ rootTypes.filter (fun t ↦ 0 < fresh t),
      ∑ ns ∈ (neighborTypes t).sym (fresh t), (spectatorCases ns.val).card) = 235 ∧
      (rootTypes.filter (fun t ↦ fresh t = 0)).card = 4 := by
  decide +kernel

theorem sqRootBound_real {x y upper : ℚ} (h : SqRootBound x y upper) :
    (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ)) ^ 2 ≤ (upper : ℝ) := by
  obtain ⟨hxq, hyq, hsq, h4q⟩ := h
  have hx : 0 ≤ (x : ℝ) := by exact_mod_cast hxq
  have hy : 0 ≤ (y : ℝ) := by exact_mod_cast hyq
  have hs : 0 ≤ (upper : ℝ) - x - y := by exact_mod_cast hsq
  have h4 : 4 * (x : ℝ) * y ≤ ((upper : ℝ) - x - y) ^ 2 := by exact_mod_cast h4q
  have hmul : Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ) = Real.sqrt ((x : ℝ) * y) :=
    (Real.sqrt_mul hx _).symm
  have hcross : 2 * Real.sqrt ((x : ℝ) * y) ≤ (upper : ℝ) - x - y := by
    have hxy := Real.sq_sqrt (mul_nonneg hx hy)
    have hnonneg := Real.sqrt_nonneg ((x : ℝ) * y)
    apply le_of_not_gt
    intro hlt
    have hsq_lt := (sq_lt_sq₀ hs (by positivity)).mpr hlt
    nlinarith
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The real square-root inequality used at each contact in the manuscript. -/
theorem contact_bound (root : Profile) (hr : root ∈ rootTypes) (hi : 0 < fresh root)
    (neighbors : Sym Profile (fresh root)) (hn : ∀ t ∈ neighbors, t ∈ neighborTypes root)
    (other : Bool) (ho : other ∈ spectatorCases neighbors.val) :
    (Real.sqrt (matrixTerm root neighbors.val other : ℝ) +
      Real.sqrt (scalarTerm root neighbors.val other : ℝ)) ^ 2 ≤ (limit root : ℝ) :=
  sqRootBound_real (contact_certificate root hr hi neighbors hn other ho)

end PEPSProofs.FrontierFive

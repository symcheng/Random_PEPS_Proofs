import Mathlib.Data.List.Basic

/-! The partial maps in `bias:prop:partialsix`. Four base-five digits
record a missing arrow (0) or a target (1 to 4). -/

namespace PEPSProofs.BiasConstant.PartialSpin

set_option maxRecDepth 12000

private def compatible (a b : ℕ) : Bool := a == 0 || a != b

private def accepts (a b c d : ℕ) : Bool :=
  compatible a b && compatible a c && compatible a d &&
  compatible b c && compatible b d && compatible c d &&
  (a != 0 || b != 0 || c == 1 || c == 2 || d == 1 || d == 2) &&
  (c != 0 || d != 0 || a == 3 || a == 4 || b == 3 || b == 4)

def digits {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) (n : ℕ) : α :=
  f (n / 125) (n / 25 % 5) (n / 5 % 5) (n % 5)

def codes : List ℕ := (List.range 625).filter (digits accepts)

theorem length_codes : codes.length = 196 := by
  decide +kernel

private def bit (v : ℕ) : ℕ := if v = 0 then 16 else 2 ^ (v - 1)

private def slot (u v : ℕ) : ℕ := if v < 16 then 1 <<< (8 * (16 * u + v)) else 0

/-- For each nonempty subset u of the domain, mark the byte at (u, image u).
An undefined target contributes 16, disabling that slot. -/
def mask (a b c d : ℕ) : ℕ :=
  let a := bit a
  let b := bit b
  let c := bit c
  let d := bit d
  slot 1 a + slot 2 b + slot 3 (a + b) +
  slot 4 c + slot 5 (a + c) + slot 6 (b + c) +
  slot 7 (a + b + c) + slot 8 d + slot 9 (a + d) +
  slot 10 (b + d) + slot 11 (a + b + d) + slot 12 (c + d) +
  slot 13 (a + c + d) + slot 14 (b + c + d) + slot 15 (a + b + c + d)

/-- Intersection counts common nonzero assignments. Each used byte
contributes 1 modulo 255, and a mask has at most 15 used bytes. -/
def overlap (x y : ℕ) : ℕ := (x &&& y) % 255

theorem overlap_comm (x y : ℕ) : overlap x y = overlap y x := by
  rw [overlap, overlap, Nat.and_comm]

structure Site where
  code : ℕ
  bits : ℕ
  size : ℕ
  cross : ℕ

def site (n : ℕ) : Site :=
  digits (fun a b c d ↦
    ⟨n, mask a b c d,
      min a 1 + min b 1 + min c 1 + min d 1,
      a / 3 + b / 3 +
        (if c = 1 ∨ c = 2 then 1 else 0) + (if d = 1 ∨ d = 2 then 1 else 0)⟩) n

def sites : List Site := codes.map site

theorem sites_length : sites.length = 196 := by
  rw [sites, List.length_map, length_codes]

def scale : ℕ := 10000000000
def denom : ℕ := 1152 ^ 3

def Site.rad (s : Site) := 2 ^ s.size - 1
def Site.lo (s : Site) : ℕ :=
  if s.size = 1 then scale else if s.size = 2 then 17320508070 else
    if s.size = 3 then 26457513110 else 38729833460
def Site.hi (s : Site) : ℕ := if s.size = 1 then scale else s.lo + 10
def Site.q (s : Site) : ℕ := max (s.hi / 2) (1000000000 * (10 * s.cross + s.size - 1))
def Site.cost (s : Site) : ℕ :=
  (1 + overlap s.bits (mask 1 2 3 4)) * 1152 ^ (4 - s.size)

def Site.check (s : Site) : Bool :=
  decide (1 ≤ s.size ∧ s.size ≤ 4 ∧ 1 ≤ s.rad ∧
    s.lo ^ 2 ≤ s.rad * scale ^ 2 ∧ s.rad * scale ^ 2 ≤ s.hi ^ 2 ∧
    0 < s.hi ∧ 0 < s.q ∧ overlap s.bits s.bits = s.rad)

set_option maxHeartbeats 2000000 in
theorem checked_sites : sites.all Site.check = true := by
  decide +kernel

def term (x y : Site) (high : Bool) : ℕ :=
  overlap x.bits y.bits * y.cost * (if high then y.q else y.hi) ^ 3

/-- Clear the denominators of the two endpoint inequalities. -/
def test (x : Site) (high : Bool) : Bool :=
  decide (125 * x.hi * (sites.map fun y ↦ term x y high).sum ≤
    132 * x.lo * x.q * denom * scale ^ 2)

def validRow (x : Site) : Bool :=
  sites.all (fun y ↦ decide (overlap x.bits y.bits ≤ x.rad)) &&
    test x false && test x true

set_option maxHeartbeats 3000000 in
theorem checked_rows : sites.all validRow = true := by
  decide +kernel

end PEPSProofs.BiasConstant.PartialSpin

import PEPSProofs.ReadoutContourCountFiniteDLongRateCertificateTools
import PEPSProofs.ReadoutContourCountFiniteDLongRateQuotient

/-! The original suffix states check legality, while their smaller
counting quotient checks the finite seed and the long-rate inequalities. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate

open LongRateCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
emit_sixteen_return_rate_tables

/-- A natural-number field at a fixed bit offset. -/
private def field (record offset width : ℕ) : ℕ :=
  (record >>> offset) % 2 ^ width

noncomputable def stateAt (i : ℕ) : Fin rawStates :=
  ⟨i % rawStates, Nat.mod_lt _ (by decide)⟩

noncomputable def countStateAt (i : ℕ) : Fin countStates :=
  ⟨i % countStates, Nat.mod_lt _ (by decide)⟩

/-- Decode packed turns from newest to oldest. -/
def decodeLatest : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | length + 1, code => ⟨code % 4 % 3, Nat.mod_lt _ (by decide)⟩ :: decodeLatest length (code / 4)

/-- Decode a chronological turn word from its packed representation. -/
def decodeWord (length code : ℕ) : List (Fin 3) :=
  (decodeLatest length code).reverse

private def wordCode (s : Fin rawStates) : ℕ :=
  field (rawField s.val) 0 32

private def successorCode (s : Fin rawStates) (r : Fin 3) : ℕ :=
  field (rawField s.val) (48 + 23 * r.val) 19

private def returningLength (s : Fin rawStates) (r : Fin 3) : ℕ :=
  2 * field (rawField s.val) (67 + 23 * r.val) 4

/-- The suffix-labelled automaton, with legality witnesses. The
unit-weight row check gives the trivial rate three. -/
def baseData : ContourMemoryData rawStates where
  start := stateAt 0
  memory := fun s ↦ let code := wordCode s; decodeWord (code.log2 / 2) code
  next := fun s r ↦ let t := successorCode s r
    if ht : t < rawStates then some ⟨t, ht⟩ else none
  returnWord := fun s r ↦ decodeWord (returningLength s r) (4 * wordCode s + r.val)
  weight := fun _ ↦ 1
  numerator := 3
  denominator := 1

def project (s : Fin rawStates) : Fin countStates :=
  countStateAt (field (rawField s.val) 32 16)

def countNext (s : Fin countStates) (r : Fin 3) : Option (Fin countStates) :=
  let t := field (quotientField s.val) (16 * r.val) 16
  if t = 0 then none else some (countStateAt (t - 1))

def seedRows (k : ℕ) (s : Fin countStates) : ℕ :=
  seedField (k * countStates + s.val)

def seedWeight := seedRows 22

def rawRowCheck (i : ℕ) : Bool :=
  let s := stateAt i
  ((List.finRange 3).all (baseData.checkTransition s)) &&
    decide ((projectedSuccessors baseData.next project s).Perm
      (projectedSuccessors countNext id (project s)))

def countRowSum (k : ℕ) (s : Fin countStates) : ℕ :=
  (countNext s 0).elim 0 (seedRows k) +
  (countNext s 1).elim 0 (seedRows k) +
  (countNext s 2).elim 0 (seedRows k)

theorem countRowSum_eq (k : ℕ) (s : Fin countStates) :
    countRowSum k s = ∑ a : Fin 3, (countNext s a).elim 0 (seedRows k) := by
  simp only [countRowSum, Fin.sum_univ_three]

def seedRowCheck (i : ℕ) : Bool :=
  let k := i / countStates
  let s := countStateAt i
  match k with
  | 0 => decide (seedRows 0 s = 1)
  | q + 1 =>
    decide (seedRows (q + 1) s = countRowSum q s) &&
      (if q = 21 then decide (25000 * countRowSum 22 s ≤ 67347 * seedRows 22 s) else true)

end PEPSProofs.ReadoutBorn.OrderSixteenRate

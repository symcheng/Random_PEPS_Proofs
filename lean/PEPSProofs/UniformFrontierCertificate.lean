import PEPSProofs.FrontierFive
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The rational weight and contraction certificate for the four base points in
the bounded-size-independent frontier induction of the manuscript. -/

namespace PEPSProofs.UniformFrontier

open FrontierFive (Profile rootTypes fresh SqRootBound)

inductive Reference where
  | two
  | three
  | four
  | five
  deriving DecidableEq

instance : Fintype Reference where
  elems := {.two, .three, .four, .five}
  complete := fun b ↦ by cases b <;> decide

def Reference.bond : Reference → ℕ
  | .two => 2
  | .three => 3
  | .four => 4
  | .five => 5

def Reference.physical : Reference → ℕ
  | .two => 4
  | _ => 3

def Reference.rate : Reference → ℚ
  | .three => 995 / 1000
  | _ => 93 / 100

def Reference.firstWeights : Reference → List ℕ
  | .two => [0, 100000, 44144, 22536, 13989, 8648, 4006, 2253]
  | .three => [0, 100000, 54948, 34538, 24630, 21039, 11561, 8001]
  | _ => [0, 100000, 61811, 45255, 33901, 33087, 20452, 15903]

def Reference.sigmaNumerators : Reference → List ℕ
  | .two => [0, 20, 38, 48, 54]
  | .three => [0, 30, 52, 62, 68]
  | .four => [0, 32, 55, 66, 72]
  | .five => [0, 33, 56, 67, 73]

def tailRatio : ℚ := 4 / 5

def Reference.weight (b : Reference) (n : ℕ) : ℚ :=
  b.firstWeights[min n 7]! / (100000 : ℚ) * tailRatio ^ (n - 7)

def Reference.sigma (b : Reference) (o : ℕ) : ℚ :=
  b.sigmaNumerators[o]! / (100 : ℚ)

def bathRows (D p c : ℕ) : ℚ := (p : ℚ) * (D : ℚ) ^ c

def allRows (D p o c : ℕ) : ℚ := bathRows D p c * (D : ℚ) ^ o

def haar (D p o c : ℕ) : ℚ :=
  bathRows D p c * ((D : ℚ) ^ 2 - 1) ^ o / (allRows D p o c ^ 2 - 1)

def matrixCharge (D p o c : ℕ) : ℚ :=
  FrontierFive.inverseSecond (allRows D p o c) *
    (1 - (1 / (D : ℚ) ^ 2)) ^ o / bathRows D p c

def scalarCharge (D p o c : ℕ) : ℚ :=
  let k := allRows D p o c
  FrontierFive.inverseSecond k * (1 + 2 / k) * haar D p o c / k

/-- The successive maxima over the sizes of one old selected endpoint. -/
def Reference.envelopePrefix (b : Reference) (o : ℕ) : ℕ → Array ℚ
  | 0 => #[1]
  | r + 1 =>
    let prev := b.envelopePrefix o r
    let next := ((List.range (min (r + 1) o)).map
      (fun j => prev[r - j]! * haar b.bond b.physical (j + 1) 0)).foldl max 0
    prev.push next

def Reference.envelope (b : Reference) (o r : ℕ) : ℚ :=
  (b.envelopePrefix o r)[r]!

def Reference.inputWeight (b : Reference) (i r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (i + 1),
    (i.choose j : ℚ) * (1 / (b.bond : ℚ)) ^ (i - j) * b.weight (r + j)

def Reference.contact (b : Reference) (root : Profile) (r : ℕ) (spectators : ℚ) : Prop :=
  let o := root.1
  let c := root.2
  let i := fresh root
  SqRootBound
    (matrixCharge b.bond b.physical o c * b.inputWeight i r)
    (scalarCharge b.bond b.physical o c * b.inputWeight i 0 * spectators)
    (b.rate * b.weight (r + o))

instance (b : Reference) (root : Profile) (r : ℕ) (spectators : ℚ) :
    Decidable (b.contact root r spectators) := by unfold Reference.contact; infer_instance

def Reference.finiteCheck (b : Reference) (root : Profile) (r : Fin 41) : Prop :=
  if fresh root = 0 then
    haar b.bond b.physical root.1 root.2 * b.weight r ≤ b.rate * b.weight (r + root.1)
  else
    b.contact root r (if r.val < 40 then b.envelope root.1 r else b.sigma root.1 ^ r.val)

instance (b : Reference) (root : Profile) (r : Fin 41) : Decidable (b.finiteCheck root r) := by
  unfold Reference.finiteCheck
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem Reference.finite_certificate (b : Reference) (root : Profile) (hroot : root ∈ rootTypes)
    (r : Fin 41) : b.finiteCheck root r := by
  have h : ∀ b : Reference, ∀ root ∈ rootTypes, ∀ r : Fin 41, b.finiteCheck root r := by
    decide +kernel
  exact h b root hroot r

set_option maxRecDepth 20000 in
theorem Reference.sigma_certificate (b : Reference) (o : Fin 4) :
    0 ≤ b.sigma (o.val + 1) ∧ b.sigma (o.val + 1) ≤ tailRatio ∧
      (∀ j : Fin 4, j ≤ o → haar b.bond b.physical (j.val + 1) 0 ≤ b.sigma (o.val + 1) ^ (j.val + 1)) := by
  have h : ∀ (b : Reference) (o : Fin 4),
      0 ≤ b.sigma (o.val + 1) ∧ b.sigma (o.val + 1) ≤ tailRatio ∧
        (∀ j : Fin 4, j ≤ o → haar b.bond b.physical (j.val + 1) 0 ≤ b.sigma (o.val + 1) ^ (j.val + 1)) := by
    decide +kernel
  exact h b o

/-- The Haar bounds checked at small spectator sizes and on the geometric tail. -/
def Reference.spectatorBound (b : Reference) (o r : ℕ) : ℚ :=
  if r < 40 then b.envelope o r else b.sigma o ^ r

theorem Reference.weight_add (b : Reference) {r : ℕ} (hr : 7 ≤ r) (n : ℕ) :
    b.weight (r + n) = b.weight r * tailRatio ^ n := by
  simp only [Reference.weight, min_eq_right hr, min_eq_right (show 7 ≤ r + n by omega),
    show r + n - 7 = (r - 7) + n by omega, pow_add, mul_assoc]

theorem Reference.inputWeight_add (b : Reference) (i : ℕ) {r : ℕ} (hr : 7 ≤ r) (n : ℕ) :
    b.inputWeight i (r + n) = b.inputWeight i r * tailRatio ^ n := by
  unfold Reference.inputWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show r + n + j = (r + j) + n by omega, b.weight_add (show 7 ≤ r + j by omega)]
  simp only [mul_assoc]

private theorem sqRootBound_scale {a b c s t : ℚ}
    (h : SqRootBound a b c) (hs : 0 ≤ s) (hst : s ≤ t) :
    SqRootBound (a * t) (b * s) (c * t) := by
  obtain ⟨ha, hb, hslack, hcross⟩ := h
  have ht := hs.trans hst
  have hmargin : (c - a - b) * t ≤ c * t - a * t - b * s := by
    rw [sub_mul, sub_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hst hb) _
  refine ⟨mul_nonneg ha ht, mul_nonneg hb hs, (mul_nonneg hslack ht).trans hmargin, ?_⟩
  calc
    4 * (a * t) * (b * s) = (4 * a * b * t) * s := by ring
    _ ≤ (4 * a * b * t) * t := mul_le_mul_of_nonneg_left hst (by positivity)
    _ = (4 * a * b) * t ^ 2 := by ring
    _ ≤ (c - a - b) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hcross (sq_nonneg _)
    _ = ((c - a - b) * t) ^ 2 := by ring
    _ ≤ (c * t - a * t - b * s) ^ 2 := pow_le_pow_left₀ (mul_nonneg hslack ht) hmargin 2

theorem Reference.sigma_le_tailRatio (b : Reference) (root : Profile) (hroot : root ∈ rootTypes) :
    0 ≤ b.sigma root.1 ∧ b.sigma root.1 ≤ tailRatio := by
  have ho : 0 < root.1 ∧ root.1 + root.2 ≤ 4 := (Finset.mem_filter.mp hroot).2
  let o : Fin 4 := ⟨root.1 - 1, by omega⟩
  have he : o.val + 1 = root.1 := by dsimp [o]; omega
  have h := b.sigma_certificate o
  rw [he] at h
  exact ⟨h.1, h.2.1⟩

/-- The last row of the finite check proves all larger spectator sizes. -/
theorem Reference.contact_certificate (b : Reference) (root : Profile) (hroot : root ∈ rootTypes)
    (hi : fresh root ≠ 0) (r : ℕ) : b.contact root r (b.spectatorBound root.1 r) := by
  by_cases hr : r < 40
  · have h := b.finite_certificate root hroot ⟨r, by omega⟩
    simpa only [Reference.finiteCheck, Fin.val_mk, ite_eq_right hi, Reference.spectatorBound, ite_eq_left hr] using h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
    let i := fresh root
    let o := root.1
    let c := root.2
    let matrix := matrixCharge b.bond b.physical o c
    let scalar := scalarCharge b.bond b.physical o c
    let σ := b.sigma o
    have h : b.contact root 40 (σ ^ 40) := by
      have h := b.finite_certificate root hroot ⟨40, by decide⟩
      simpa only [Reference.finiteCheck, Fin.val_mk, ite_eq_right hi, ite_eq_right (by decide : ¬ 40 < 40)] using h
    have hBase : SqRootBound (matrix * b.inputWeight i 40)
        (scalar * b.inputWeight i 0 * σ ^ 40) (b.rate * b.weight (40 + o)) := h
    obtain ⟨hσ₀, hσ⟩ := b.sigma_le_tailRatio root hroot
    have hScaled := sqRootBound_scale hBase (pow_nonneg hσ₀ n) (pow_le_pow_left₀ hσ₀ hσ n)
    have hlarge : ¬ 40 + n < 40 := by omega
    change SqRootBound (matrix * b.inputWeight i (40 + n))
      (scalar * b.inputWeight i 0 * b.spectatorBound o (40 + n)) (b.rate * b.weight (40 + n + o))
    rw [b.inputWeight_add i (by decide : 7 ≤ 40), Reference.spectatorBound, ite_eq_right hlarge,
      show 40 + n + o = (40 + o) + n by omega, b.weight_add (show 7 ≤ 40 + o by omega), pow_add]
    simpa only [mul_assoc] using hScaled

theorem Reference.detached_certificate (b : Reference) (root : Profile) (hroot : root ∈ rootTypes)
    (hi : fresh root = 0) (r : ℕ) :
    haar b.bond b.physical root.1 root.2 * b.weight r ≤ b.rate * b.weight (r + root.1) := by
  by_cases hr : r ≤ 40
  · simpa only [Reference.finiteCheck, ite_eq_left hi, Fin.val_mk] using
      (b.finite_certificate root hroot ⟨r, by omega⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 40 ≤ r)
    have h := b.finite_certificate root hroot ⟨40, by decide⟩
    simp only [Reference.finiteCheck, ite_eq_left hi] at h
    rw [b.weight_add (by decide : 7 ≤ 40),
      show 40 + n + root.1 = (40 + root.1) + n by omega,
      b.weight_add (show 7 ≤ 40 + root.1 by omega), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num [tailRatio]) _)

theorem Reference.rate_range (b : Reference) : 0 < b.rate ∧ b.rate < 1 := by
  cases b <;> decide +kernel

theorem Reference.weight_zero (b : Reference) : b.weight 0 = 0 := by
  cases b <;> decide +kernel

private theorem Reference.weight_prefix_bounds (b : Reference) (n : Fin 8) (hn : 0 < n.val) :
    0 < b.weight n ∧ b.weight n ≤ 1 ∧ tailRatio ^ n.val ≤ 10 * b.weight n := by
  have h : ∀ (b : Reference) (n : Fin 8), 0 < n.val →
      0 < b.weight n ∧ b.weight n ≤ 1 ∧ tailRatio ^ n.val ≤ 10 * b.weight n := by
    decide +kernel
  exact h b n hn

/-- The positive weights bound the geometric initial estimate with a single
constant, and are uniformly at most one. -/
theorem Reference.weight_bounds (b : Reference) {n : ℕ} (hn : 0 < n) :
    0 < b.weight n ∧ b.weight n ≤ 1 ∧ tailRatio ^ n ≤ 10 * b.weight n := by
  by_cases hsmall : n < 8
  · exact b.weight_prefix_bounds ⟨n, hsmall⟩ hn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ n)
    have ⟨hpos, hle, hinit⟩ := b.weight_prefix_bounds ⟨7, by decide⟩ (by decide)
    have ht : 0 < tailRatio := by norm_num [tailRatio]
    have htail : tailRatio ^ j ≤ 1 := pow_le_one₀ ht.le (by norm_num [tailRatio])
    rw [b.weight_add (le_refl 7), pow_add]
    refine ⟨mul_pos hpos (pow_pos ht _), ?_, ?_⟩
    · calc
        _ ≤ 1 * tailRatio ^ j := mul_le_mul_of_nonneg_right hle (pow_nonneg ht.le _)
        _ ≤ 1 := by simpa only [one_mul] using htail
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hinit (pow_nonneg ht.le _)

end PEPSProofs.UniformFrontier

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

/-! Bounded natural-number distinct counts for packed Wick orbit certificates. -/

namespace PEPSProofs.ReadoutBorn

private def lowBitZero (x : ℕ) : Bool := x % 2 == 0

/-- Count the distinct natural words by partitioning the low bit and removing
it from each half. The supplied bit bound fixes the recursion depth. -/
def radixDistinctCount : ℕ → List ℕ → ℕ
  | 0, xs => if xs.isEmpty then 0 else 1
  | _ + 1, [] => 0
  | _ + 1, [_] => 1
  | n + 1, a :: b :: tail =>
      let halves := (a :: b :: tail).partition lowBitZero
      radixDistinctCount n (halves.1.map (· / 2)) + radixDistinctCount n (halves.2.map (· / 2))

private theorem card_divided_filter (xs : List ℕ) (test : ℕ → Bool)
    (hbit : ∀ a b, test a = true → test b = true → a % 2 = b % 2) :
    ((xs.filter test).map (· / 2)).toFinset.card =
      (xs.toFinset.filter fun a ↦ test a = true).card := by
  have he : ((xs.filter test).map (· / 2)).toFinset =
      (xs.toFinset.filter fun a ↦ test a = true).image (· / 2) := by
    ext
    simp [and_assoc]
  rw [he]
  apply Finset.card_image_of_injOn
  intro a ha b hb hdiv
  change a / 2 = b / 2 at hdiv
  have hrem := hbit a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  omega

/-- For inputs fitting within the supplied bit bound, the bounded program
computes the cardinality of the underlying set. -/
theorem radixDistinctCount_eq_card (n : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a < 2 ^ n) :
    radixDistinctCount n xs = xs.toFinset.card := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [radixDistinctCount]
    | cons a tl =>
      have hz (x : ℕ) (hx : x ∈ a :: tl) : x = 0 := by simpa using h x hx
      have he : (a :: tl).toFinset = {0} := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_singleton]
        exact ⟨hz x, fun hx ↦ hx ▸ (hz a (by simp) ▸ (List.mem_cons_self : a ∈ a :: tl))⟩
      rw [he]
      rfl
  | succ n ih =>
    cases xs with
    | nil => simp [radixDistinctCount]
    | cons a tl =>
      cases tl with
      | nil => simp [radixDistinctCount]
      | cons b tail =>
        let xs := a :: b :: tail
        have hdiv (test : ℕ → Bool) (x : ℕ) (hx : x ∈ ((xs.filter test).map (· / 2))) :
            x < 2 ^ n := by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          have hv' := h v (List.mem_of_mem_filter hv)
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa only [Nat.pow_succ] using hv')
        change radixDistinctCount n ((xs.partition lowBitZero).1.map (· / 2)) +
          radixDistinctCount n ((xs.partition lowBitZero).2.map (· / 2)) = xs.toFinset.card
        simp only [List.partition_eq_filter_filter]
        rw [ih _ (hdiv lowBitZero), ih _ (hdiv (not ∘ lowBitZero))]
        rw [card_divided_filter _ lowBitZero, card_divided_filter _ (not ∘ lowBitZero)]
        · simpa only [Function.comp_apply, Bool.not_eq_true', Bool.eq_false_iff] using
            Finset.card_filter_add_card_filter_not (s := xs.toFinset) (fun a ↦ lowBitZero a = true)
        · intro x y hx hy
          simp only [Function.comp_apply, lowBitZero, Bool.not_eq_true', Bool.eq_false_iff] at hx hy
          have hx' : x % 2 ≠ 0 := fun he ↦ hx (beq_iff_eq.mpr he)
          have hy' : y % 2 ≠ 0 := fun he ↦ hy (beq_iff_eq.mpr he)
          omega
        · intro x y hx hy
          simp only [lowBitZero, beq_iff_eq] at hx hy
          exact hx.trans hy.symm

/-- The bounded counter can substitute for duplicate removal followed by length. -/
theorem radixDistinctCount_eq_dedup_length (n : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, a < 2 ^ n) : radixDistinctCount n xs = xs.dedup.length := by
  rw [radixDistinctCount_eq_card n xs h, ← List.toFinset_dedup,
    List.toFinset_card_of_nodup (List.nodup_dedup _)]

example : radixDistinctCount 0 [0, 0, 0] = 1 := by decide +kernel
example : radixDistinctCount 4 [2, 15, 4, 2, 4, 9, 3, 9, 15] = 5 := by decide +kernel

end PEPSProofs.ReadoutBorn

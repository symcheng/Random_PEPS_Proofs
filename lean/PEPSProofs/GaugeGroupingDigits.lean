import Mathlib.Data.Nat.Digits.Lemmas
import QICLean.Algebra.MatrixUnitaryBetween

/-! Isometric digit registers for virtual labels passing through a boundary strip. -/

open Matrix

namespace PEPSProofs.GaugeGrouping

variable {p d : ℕ}

/-- After `t` emission sites, the carried label is the quotient by `p^t`. -/
def residualLabel (d p : ℕ) (t : ℕ) (a : Fin d) : Fin d :=
  ⟨a.val / p ^ t, (Nat.div_le_self _ _).trans_lt a.isLt⟩

/-- A site emits the low base-`p` digit and passes the quotient. -/
def emitDigit (hp : 0 < p) (a : Fin d) : Fin p × Fin d :=
  (⟨a.val % p, Nat.mod_lt _ hp⟩, ⟨a.val / p, (Nat.div_le_self _ _).trans_lt a.isLt⟩)

theorem emitDigit_residual (hp : 0 < p) (a : Fin d) (t : ℕ) :
    (emitDigit hp (residualLabel d p t a)).2 = residualLabel d p (t + 1) a := by
  exact Fin.ext (by simp [emitDigit, residualLabel, Nat.div_div_eq_div_mul, pow_succ])

theorem residualLabel_final (hp : 2 ≤ p) (a : Fin d) :
    (residualLabel d p (Nat.clog p d) a).val = 0 :=
  Nat.div_eq_of_lt (a.isLt.trans_le (Nat.le_pow_clog (by omega) d))

/-- The sequence of physical digits stored at the active sites of the path. -/
def encodedDigits (hp : 2 ≤ p) (a : Fin d) : Fin (Nat.clog p d) → Fin p :=
  fun t ↦ (emitDigit (by omega) (residualLabel d p t a)).1

private theorem eq_of_quotient_digits (hp : 0 < p) (s : ℕ) {a b : ℕ}
    (ha : a < p ^ s) (hb : b < p ^ s)
    (h : ∀ t < s, a / p ^ t % p = b / p ^ t % p) : a = b := by
  induction s generalizing a b with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at ha hb; exact ha.trans hb.symm
  | succ s ih =>
    have hm : a % p = b % p := by simpa using h 0 (by omega)
    have hqa : a / p < p ^ s := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using ha)
    have hqb : b / p < p ^ s := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hb)
    have hq := ih hqa hqb (fun t ht ↦ by
      simp only [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (t + 1) (by omega))
    calc
      a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
      _ = b % p + p * (b / p) := by rw [hm, hq]
      _ = b := Nat.mod_add_div b p

theorem encodedDigits_injective (hp : 2 ≤ p) :
    Function.Injective (encodedDigits (d := d) hp) := by
  intro a b hab
  apply Fin.ext
  have hpow := Nat.le_pow_clog (by omega : 1 < p) d
  exact eq_of_quotient_digits (by omega) _ (a.isLt.trans_le hpow) (b.isLt.trans_le hpow)
    (fun t ht ↦ congrArg Fin.val (congrFun hab ⟨t, ht⟩))

/-- The path sends every input basis state to the basis state for its emitted digits. -/
def digitPathIsometry (hp : 2 ≤ p) : Matrix (Fin (Nat.clog p d) → Fin p) (Fin d) ℂ :=
  basisInclusion ⟨encodedDigits hp, encodedDigits_injective hp⟩

theorem digitPathIsometry_isIsometry (hp : 2 ≤ p) :
    (digitPathIsometry (d := d) hp).IsIsometry :=
  basisInclusion_isIsometry _

end PEPSProofs.GaugeGrouping

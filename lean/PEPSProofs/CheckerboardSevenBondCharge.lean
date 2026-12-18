import PEPSProofs.CheckerboardSevenBondJoint
import PEPSProofs.CheckerboardSevenCertificate

/-! Joint prices for the 27 binary operations. The traced dimer targets use the
smallest column and row counts. Proving those inverse integrals is separate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical ENNReal
set_option maxRecDepth 4096

/-- The only nonzero operation multipliers in the full-color dual.
The last 10 units account for one copy of the verifier tolerance. -/
def operationCharge (b : CheckerboardSevenBlock) (h : ℕ) : ℚ :=
  (972623 * (b.blackCount : ℚ) + 603742 * b.whiteCount -
    272162 * h - 112545 * b.earlierEdges + 10) / 10000000

/-- Reuse the white singleton with no gifts, except for the two-gift
black singleton where the 98-row arithmetic gives a sharper bound. -/
def tracedTarget (b : CheckerboardSevenBlock) (h : ℕ) : ℚ :=
  match b with
  | .inl i => if h = 2 then 101830 / 100000
    else checkerboardSevenInverseEndpoint (.inr (.inl i)) 0
  | .inr (.inl _) => checkerboardSevenInverseEndpoint b 0
  | .inr (.inr _) =>
    (if h = 0 then 11384288 else if h = 1 then 11253678 else 10849061) / 10000000

theorem operation_count :
    (∑ b : CheckerboardSevenBlock, (b.capacity + 1)) = 27 := by
  decide +kernel

theorem operation_targets :
    ∀ (b : CheckerboardSevenBlock) (k : Fin 3), k.val ≤ b.capacity →
      let t := operationCharge b k.val / 3
      0 < checkerboardSevenInverseEndpoint b k.val ∧ 0 < tracedTarget b k.val ∧
      |t| ≤ 1 ∧ 0 ≤ expMinorant t ∧
      checkerboardSevenInverseEndpoint b k.val * tracedTarget b k.val ≤ expMinorant t ^ 8 := by
  decide +kernel

theorem operation_exp (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    0 < (checkerboardSevenInverseEndpoint b h : ℝ) ∧ 0 < (tracedTarget b h : ℝ) ∧
    (checkerboardSevenInverseEndpoint b h : ℝ) * tracedTarget b h ≤
      Real.exp (8 / 3 * (operationCharge b h : ℝ)) := by
  have cap : ∀ x : CheckerboardSevenBlock, x.capacity ≤ 2 := by decide +kernel
  obtain ⟨ha, hz, ht, hp, hc⟩ := operation_targets b ⟨h, by have := cap b; omega⟩ hh
  refine ⟨Rat.cast_pos.mpr ha, Rat.cast_pos.mpr hz, ?_⟩
  have he := (Rat.cast_le (K := ℝ)).mpr hc
  rw [Rat.cast_pow] at he
  have H := he.trans (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hp) (expMinorant_le ht) 8)
  rw [← Real.exp_nat_mul] at H
  push_cast at H
  exact H.trans_eq (congrArg Real.exp (by ring))

theorem paired_price {a z q : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hp : a * z ≤ Real.exp (8 / 3 * q)) :
    ENNReal.ofReal a ^ (3 / 8 : ℝ) * ENNReal.ofReal z ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp q) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 8),
    ← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_rpow_of_nonneg (mul_pos ha hz).le (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (mul_pos ha hz).le hp
    (by norm_num : (0 : ℝ) ≤ 3 / 8)).trans_eq ?_)
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

theorem operation_price (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ) ^ (3 / 8 : ℝ) *
      ENNReal.ofReal (tracedTarget b h : ℝ) ^ (3 / 8 : ℝ) ≤
        ENNReal.ofReal (Real.exp (operationCharge b h : ℝ)) := by
  obtain ⟨ha, hz, hp⟩ := operation_exp b hh
  exact paired_price ha hz hp

end PEPSProofs.ReadoutBorn.CheckerboardSeven

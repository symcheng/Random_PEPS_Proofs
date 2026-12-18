import PEPSProofs.ReadoutPurePathNormalization
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! The inverse fourth energy is evaluated in the extended nonnegative reals
for the Schmidt comparison, so zero energy gives an infinite cost. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

def seedInverseFourth (x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal x)⁻¹ ^ 4

theorem seedInverseFourth_measurable : Measurable seedInverseFourth :=
  (ENNReal.measurable_ofReal.inv).pow_const 4

theorem seedInverseFourth_eq_of_pos {x : ℝ} (hx : 0 < x) :
    seedInverseFourth x = ENNReal.ofReal (x⁻¹ ^ 4) := by
  rw [seedInverseFourth, ENNReal.ofReal_pow (inv_nonneg.mpr hx.le), ENNReal.ofReal_inv_of_pos hx]

theorem seedInverseFourth_zero : seedInverseFourth 0 = ∞ := by
  simp [seedInverseFourth]

theorem seedInverseFourth_finset_jensen {A : Type*} [Fintype A] (w x : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (hx : ∀ a, 0 ≤ x a) :
    seedInverseFourth (∑ a, w a * x a) ≤ ∑ a, ENNReal.ofReal (w a) * seedInverseFourth (x a) := by
  classical
  by_cases hzero : ∃ a, 0 < w a ∧ x a = 0
  · obtain ⟨a, ha, hxa⟩ := hzero
    have ht : ENNReal.ofReal (w a) * seedInverseFourth (x a) = ∞ := by
      rw [hxa, seedInverseFourth_zero, ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr ha).ne')]
    exact le_top.trans (ht ▸ Finset.single_le_sum (f := fun a ↦ ENNReal.ofReal (w a) * seedInverseFourth (x a))
      (fun _ _ ↦ zero_le) (Finset.mem_univ a))
  let y a := if w a = 0 then 1 else x a
  have hy (a) : 0 < y a := by
    by_cases ha : w a = 0
    · simp [y, ha]
    · have hxa : x a ≠ 0 := fun hh ↦ hzero ⟨a, lt_of_le_of_ne (hw a) (Ne.symm ha), hh⟩
      simp only [y, ha, ite_false]
      exact lt_of_le_of_ne (hx a) hxa.symm
  have hsum_y : 0 < ∑ a, w a * y a := by
    have ha : ∃ a, 0 < w a := by
      by_contra! h
      have hs0 := Finset.sum_nonpos (s := (Finset.univ : Finset A)) (fun a _ ↦ h a)
      linarith
    obtain ⟨a, ha⟩ := ha
    exact (mul_pos ha (hy a)).trans_le (Finset.single_le_sum (f := fun a ↦ w a * y a)
      (fun b _ ↦ mul_nonneg (hw b) (hy b).le) (Finset.mem_univ a))
  have hleft : (∑ a, w a * x a) = ∑ a, w a * y a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : w a = 0 <;> simp [y, ha]
  have hright : (∑ a, ENNReal.ofReal (w a) * seedInverseFourth (x a)) =
      ∑ a, ENNReal.ofReal (w a) * seedInverseFourth (y a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : w a = 0 <;> simp [y, ha]
  have hconv := (strictConvexOn_zpow (m := -4) (by decide) (by decide)).convexOn
  have hreal := hconv.map_sum_le (t := Finset.univ) (w := w) (p := y)
    (fun a _ ↦ hw a) hs (fun a _ ↦ hy a)
  simp only [zpow_neg, smul_eq_mul] at hreal
  rw [hleft, hright, seedInverseFourth_eq_of_pos hsum_y]
  calc
    _ ≤ ENNReal.ofReal (∑ a, w a * (y a)⁻¹ ^ 4) := ENNReal.ofReal_le_ofReal (by simpa only [inv_pow] using! hreal)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (hw a) (pow_nonneg (inv_nonneg.mpr (hy a).le) _))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [seedInverseFourth_eq_of_pos (hy a), ENNReal.ofReal_mul (hw a)]

end PEPSProofs.ReadoutBorn

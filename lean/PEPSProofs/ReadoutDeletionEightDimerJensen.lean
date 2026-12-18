import PEPSProofs.ReadoutSeedJensen

/-! The extended inverse power used in a dimer Schmidt comparison.
It agrees with the standard scalar inverse moment on positive energies. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Use the extended nonnegative inverse power so a vanishing energy
has infinite cost. -/
def readoutInverseEnergy (r x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal x)⁻¹ ^ r

theorem measurable_readoutInverseEnergy (r : ℝ) : Measurable (readoutInverseEnergy r) :=
  (ENNReal.measurable_ofReal.inv).pow_const r

theorem readoutInverseEnergy_of_pos {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    readoutInverseEnergy r x = ENNReal.ofReal (x ^ (-r)) := by
  rw [readoutInverseEnergy, ← ENNReal.ofReal_inv_of_pos hx,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hx.le) hr,
    Real.inv_rpow hx.le, Real.rpow_neg hx.le]

private theorem readoutInverseEnergy_zero {r : ℝ} (hr : 0 < r) :
    readoutInverseEnergy r 0 = ∞ := by
  simp [readoutInverseEnergy, ENNReal.top_rpow_of_pos hr]

private theorem convexOn_readoutInverseRpow {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (x⁻¹) ^ r) := by
  have hInv : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
    simpa only [zpow_neg, zpow_one] using
      (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hInv.2 hx hy ha hb hab
  have hx' : 0 ≤ x⁻¹ := inv_nonneg.mpr (Set.mem_Ioi.mp hx).le
  have hy' : 0 ≤ y⁻¹ := inv_nonneg.mpr (Set.mem_Ioi.mp hy).le
  have hPos : 0 < a • x + b • y := hInv.1 hx hy ha hb hab
  exact (Real.rpow_le_rpow (inv_nonneg.mpr hPos.le) h (zero_le_one.trans hr)).trans
    ((convexOn_rpow hr).2 hx' hy' ha hb hab)

/-- Jensen's inequality for finite mixtures of nonnegative Gaussian
energies, including a component that vanishes. -/
theorem readoutInverseEnergy_finset_jensen {r : ℝ} (hr : 1 ≤ r) {A : Type*} [Fintype A]
    (w x : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (hx : ∀ a, 0 ≤ x a) :
    readoutInverseEnergy r (∑ a, w a * x a) ≤
      ∑ a, ENNReal.ofReal (w a) * readoutInverseEnergy r (x a) := by
  classical
  have hr' : 0 < r := zero_lt_one.trans_le hr
  by_cases hzero : ∃ a, 0 < w a ∧ x a = 0
  · obtain ⟨a, ha, hxa⟩ := hzero
    have ht : ENNReal.ofReal (w a) * readoutInverseEnergy r (x a) = ∞ := by
      rw [hxa, readoutInverseEnergy_zero hr', ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
    exact le_top.trans (ht ▸ Finset.single_le_sum
      (f := fun a ↦ ENNReal.ofReal (w a) * readoutInverseEnergy r (x a))
      (fun _ _ ↦ zero_le) (Finset.mem_univ a))
  let y a := if w a = 0 then 1 else x a
  have hy (a) : 0 < y a := by
    by_cases ha : w a = 0
    · simp [y, ha]
    · have hxa : x a ≠ 0 := fun hh ↦ hzero ⟨a, lt_of_le_of_ne (hw a) (Ne.symm ha), hh⟩
      simp only [y, ite_eq_right ha]
      exact lt_of_le_of_ne (hx a) hxa.symm
  have hyPos : 0 < ∑ a, w a * y a := by
    obtain ⟨a, ha⟩ : ∃ a, 0 < w a := by
      by_contra! hn
      have := Finset.sum_nonpos (s := (Finset.univ : Finset A)) (fun a _ ↦ hn a)
      linarith
    exact (mul_pos ha (hy a)).trans_le (Finset.single_le_sum (f := fun a ↦ w a * y a)
      (fun b _ ↦ mul_nonneg (hw b) (hy b).le) (Finset.mem_univ a))
  have hleft : (∑ a, w a * x a) = ∑ a, w a * y a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : w a = 0 <;> simp [y, ha]
  have hright : (∑ a, ENNReal.ofReal (w a) * readoutInverseEnergy r (x a)) =
      ∑ a, ENNReal.ofReal (w a) * readoutInverseEnergy r (y a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : w a = 0 <;> simp [y, ha]
  have hReal := (convexOn_readoutInverseRpow hr).map_sum_le (t := Finset.univ) (w := w) (p := y)
    (fun a _ ↦ hw a) hs (fun a _ ↦ hy a)
  simp only [smul_eq_mul] at hReal
  rw [hleft, hright, readoutInverseEnergy_of_pos hr'.le hyPos, Real.rpow_neg hyPos.le, ← Real.inv_rpow hyPos.le]
  calc
    _ ≤ ENNReal.ofReal (∑ a, w a * (y a)⁻¹ ^ r) := ENNReal.ofReal_le_ofReal hReal
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (hw a) (Real.rpow_nonneg (inv_nonneg.mpr (hy a).le) _))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [readoutInverseEnergy_of_pos hr'.le (hy a), Real.rpow_neg (hy a).le,
        ← Real.inv_rpow (hy a).le, ENNReal.ofReal_mul (hw a)]

end PEPSProofs.ReadoutBorn

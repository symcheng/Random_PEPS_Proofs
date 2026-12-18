import PEPSProofs.CheckerboardSevenBondPrices
import PEPSProofs.ReadoutWickPeeling

/-! Hermitian endpoint reversal and the root estimate for a connected lift. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical ComplexConjugate
set_option maxRecDepth 4096

variable {D : ℕ} [NeZero D]

theorem leftSpin_conj (j : Fin 8 → Fin (D ^ 2)) (x : WickEightSpin) :
    conj (leftSpin j x) = rightSpin j x := by
  unfold leftSpin rightSpin
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ kernel_conj _ _) ?_
  rw [spinMatch, wickMatchingWeight_eq_ite]
  split <;> simp

theorem sector_conj (x y : WickEightSpin) (I : Pattern) :
    conj (sector D x y I) = sector D y x I := by
  rw [sector, map_sum, sector]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : flags b = I
  · rw [ite_eq_left hb, ite_eq_left hb, edgeSpin, edgeSpin, map_mul,
      leftSpin_conj, ← leftSpin_conj _ y, starRingEnd_self_apply, mul_comm]
  rw [ite_eq_right hb, ite_eq_right hb, map_zero]

theorem kernel_comm (x y : WickEightSpin) : kernel D x y = kernel D y x := by
  unfold kernel
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← sector_conj, Complex.norm_conj]

theorem kernelNumerator_comm (x y : WickEightSpin) :
    kernelNumerator x y = kernelNumerator y x := by
  have h := kernel_comm (D := 7) x y
  rw [kernel_value, kernel_value, Rat.cast_inj] at h
  apply Nat.cast_injective (R := ℚ)
  rw [kernelNumerator_eq, kernelNumerator_eq, h]

theorem gaugeData_bounded :
    gaugeData.toList.all (fun z ↦ decide (z.1 ≤ 10000000 ∧ z.2 ≤ 10000000)) = true := by
  rfl

theorem sevenGauge_le_one (c : Bool) {x : WickEightSpin} (hx : x ∈ wickEightSpinStates) :
    (gauge sevenGauge c x : ℝ) ≤ 1 := by
  obtain ⟨a, ha⟩ := wickEightSixOrbits_cover hx
  have hi : a.val < gaugeData.size := by rw [gaugeData_size]; exact a.isLt
  have h := of_decide_eq_true (List.all_eq_true.mp gaugeData_bounded _
    (Array.getElem_mem_toList hi))
  have he : sevenGauge c a ≤ 10000000 := by cases c; exact h.1; exact h.2
  rw [gauge_orbit sevenGauge c ha, gaugeEntry]
  push_cast
  rw [div_le_iff₀ (by norm_num), one_mul]
  exact_mod_cast he

local notation "rep" => wickEightSixRepresentative

theorem massNumerator_parent (i : ℕ) {a : WickEightSixOrbitIndex} (b : WickEightSixOrbitIndex)
    {x : WickEightSpin} (hx : x ∈ wickEightOrbit (rep a)) :
    massNumerator i a b = ∑ y ∈ wickEightOrbit (rep b), kernelNumerator x y ^ i := by
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp hx
  let f := MulAut.conj (wickEightPairRelabel p u)
  unfold massNumerator
  refine Finset.sum_equiv f.toEquiv (fun y ↦ ?_) (fun y _ ↦ ?_)
  · have he : f y ∈ wickEightOrbit y := mem_wickEightOrbit_iff.mpr ⟨p, u, rfl⟩
    change _ ↔ f y ∈ _
    constructor
    · intro hy
      exact (wickEightOrbit_eq_of_mem hy).le he
    intro hy
    exact ((wickEightOrbit_eq_of_mem he).symm.trans (wickEightOrbit_eq_of_mem hy)).le
      (wickEightOrbit_self y)
  apply congrArg (· ^ i)
  apply Nat.cast_injective (R := ℚ)
  change _ = (kernelNumerator (f (rep a)) (f y) : ℚ)
  unfold f
  rw [kernelNumerator_eq, kernelNumerator_eq, kernelValue_relabel]

theorem massNumerator_balance (i : ℕ) (a b : WickEightSixOrbitIndex) :
    wickEightSixOrbitSize a * massNumerator i a b =
      wickEightSixOrbitSize b * massNumerator i b a := by
  have h (j k : WickEightSixOrbitIndex) :
      wickEightSixOrbitSize j * massNumerator i j k =
        ∑ x ∈ wickEightOrbit (rep j), ∑ y ∈ wickEightOrbit (rep k), kernelNumerator x y ^ i := by
    rw [← wickEightSixOrbitSize_eq, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hx ↦ massNumerator_parent i k hx
  rw [h, h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
    congrArg (· ^ i) (kernelNumerator_comm x y)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

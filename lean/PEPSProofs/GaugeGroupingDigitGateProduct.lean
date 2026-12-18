import PEPSProofs.GaugeGroupingDigits

/-! The ordered product of virtual digit-emission matrices records exactly one label. -/

open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- The virtual transition of one wire for a fixed emitted physical digit. -/
def digitGateMatrix {p d : ℕ} (hp : 0 < p) (σ : Fin p) : Matrix (Fin d) (Fin d) ℂ :=
  fun y x ↦ if σ = (emitDigit hp x).1 ∧ y = (emitDigit hp x).2 then 1 else 0

/-- Consecutive one-wire digit gates read the least significant digit first. -/
def digitGateProduct {p d : ℕ} (hp : 0 < p) : (n : ℕ) → (Fin n → Fin p) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | n + 1, σ => digitGateMatrix hp (σ (Fin.last n)) * digitGateProduct hp n (fun j ↦ σ j.castSucc)

theorem digitGateProduct_apply {p d : ℕ} (hp : 0 < p) (n : ℕ) (σ : Fin n → Fin p) (x y : Fin d) :
    digitGateProduct hp n σ y x =
      if y = residualLabel d p n x ∧
        (∀ j : Fin n, σ j = (emitDigit hp (residualLabel d p j.val x)).1) then 1 else 0 := by
  classical
  induction n generalizing y with
  | zero =>
    have h0 : residualLabel d p 0 x = x := Fin.ext (by simp [residualLabel])
    simp [digitGateProduct, Matrix.one_apply, h0]
  | succ n ih =>
    let z := residualLabel d p n x
    let headDigits (j : Fin n) := σ j.castSucc
    have hrecord :
        (∀ j : Fin (n + 1), σ j = (emitDigit hp (residualLabel d p j.val x)).1) ↔
          (∀ j : Fin n, headDigits j = (emitDigit hp (residualLabel d p j.val x)).1) ∧
          σ (Fin.last n) = (emitDigit hp z).1 := by
      constructor
      · intro h
        exact ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩
      · rintro ⟨h₁,h₂⟩ j
        exact Fin.lastCases h₂ (fun j ↦ h₁ j) j
    rw [digitGateProduct, Matrix.mul_apply]
    have hEval (j : Fin d) : digitGateProduct hp n (fun t ↦ σ t.castSucc) j x =
        if j = residualLabel d p n x ∧
          (∀ t : Fin n, σ t.castSucc = (emitDigit hp (residualLabel d p t.val x)).1) then 1 else 0 :=
      ih (fun t : Fin n ↦ σ t.castSucc) j
    simp_rw [hEval]
    by_cases h : ∀ j : Fin n, σ j.castSucc = (emitDigit hp (residualLabel d p j.val x)).1
    · have hsum :
          (∑ j : Fin d, digitGateMatrix hp (σ (Fin.last n)) y j *
            (if j = residualLabel d p n x then 1 else 0)) = digitGateMatrix hp (σ (Fin.last n)) y z := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, z]
      simp only [h, implies_true, and_true]
      rw [hsum]
      rcases hrecord with ⟨_, hback⟩
      have hiff : (∀ j : Fin (n + 1), σ j = (emitDigit hp (residualLabel d p j.val x)).1) ↔
          σ (Fin.last n) = (emitDigit hp z).1 :=
        ⟨fun h' ↦ h' (Fin.last n), fun h' ↦ hback ⟨h,h'⟩⟩
      unfold digitGateMatrix
      have hz : (emitDigit hp z).2 = residualLabel d p (n + 1) x := emitDigit_residual hp x n
      by_cases hfinal : σ (Fin.last n) = (emitDigit hp z).1
      · have hall := hiff.mpr hfinal
        simp only [hfinal, hall, hz, true_and, implies_true, and_true]
      · have hall : ¬ (∀ j : Fin (n + 1),
            σ j = (emitDigit hp (residualLabel d p j.val x)).1) := fun ha ↦ hfinal (hiff.mp ha)
        simp only [hfinal, false_and, hall, and_false, ite_false]
    · have hh : ¬ (∀ j : Fin (n + 1), σ j = (emitDigit hp (residualLabel d p j.val x)).1) :=
        fun he ↦ h (hrecord.mp he).1
      simp [h, hh]

/-- After enough digits the virtual output is zero, and the physical word uniquely specifies
the input label. -/
theorem digitGateProduct_complete {p d : ℕ} [NeZero d] (hp : 2 ≤ p) (σ : Fin (Nat.clog p d) → Fin p)
    (x y : Fin d) :
    digitGateProduct (by omega) (Nat.clog p d) σ y x =
      if y = 0 ∧ σ = encodedDigits hp x then 1 else 0 := by
  classical
  rw [digitGateProduct_apply]
  have hzero : residualLabel d p (Nat.clog p d) x = 0 := Fin.ext (residualLabel_final hp x)
  rw [hzero]
  have hcast : (∀ j : Fin (Nat.clog p d), σ j =
      (emitDigit (by omega : 0 < p) (residualLabel d p j.val x)).1) ↔ σ = encodedDigits hp x :=
    ⟨funext, fun h ↦ congrFun h⟩
  simp only [hcast]

end PEPSProofs.GaugeGrouping

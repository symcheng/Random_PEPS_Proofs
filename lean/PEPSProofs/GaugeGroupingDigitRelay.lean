import PEPSProofs.GaugeGroupingBoundaryGeometry

/-! The exact local advance and copy constraints along one checkerboard digit path. -/

namespace PEPSProofs.GaugeGrouping

/-- Number of digits emitted strictly before a given site on a checkerboard wire. -/
def checkerboardDigitsBefore (offset : Fin 2) (t : ℕ) : ℕ :=
  (t + (1 - offset.val)) / 2

theorem checkerboardDigitsBefore_zero (offset : Fin 2) : checkerboardDigitsBefore offset 0 = 0 := by
  fin_cases offset <;> decide

theorem checkerboardDigitsBefore_evenEnd (offset : Fin 2) (s : ℕ) :
    checkerboardDigitsBefore offset (2 * s) = s := by
  fin_cases offset <;> simp [checkerboardDigitsBefore]
  omega

theorem checkerboardDigitsBefore_emit (offset : Fin 2) (s : ℕ) :
    checkerboardDigitsBefore offset (2 * s + offset.val) = s := by
  fin_cases offset <;> simp [checkerboardDigitsBefore] <;> omega

theorem checkerboardDigitsBefore_succ (offset : Fin 2) (t : ℕ) :
    checkerboardDigitsBefore offset (t + 1) =
      checkerboardDigitsBefore offset t + if t % 2 = offset.val then 1 else 0 := by
  unfold checkerboardDigitsBefore
  have ho := offset.isLt
  split <;> omega

/-- An emitting vertex stores one digit. A copy vertex leaves the physical label available
to the other wire at a crossing. -/
def digitWireStep {p d : ℕ} (hp : 0 < p) (offset : Fin 2) (t : ℕ)
    (physical : Fin p) (input output : Fin d) : Prop :=
  if t % 2 = offset.val
  then physical = (emitDigit hp input).1 ∧ output = (emitDigit hp input).2
  else output = input

/-- The virtual labels along a checkerboard wire are forced by its boundary input. -/
theorem digitRelay_eq_residual {p d s : ℕ} (hp : 0 < p) (offset : Fin 2)
    (a : Fin d) (q : Fin (2 * s + 1) → Fin d) (σ : Fin (2 * s) → Fin p)
    (h0 : q 0 = a)
    (hstep : ∀ t : Fin (2 * s), digitWireStep hp offset t.val (σ t) (q t.castSucc) (q t.succ))
    (i : Fin (2 * s + 1)) :
    q i = residualLabel d p (checkerboardDigitsBefore offset i.val) a := by
  have h : ∀ t (ht : t < 2 * s + 1), q ⟨t, ht⟩ =
      residualLabel d p (checkerboardDigitsBefore offset t) a := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [checkerboardDigitsBefore_zero]
      exact h0.trans (Fin.ext (by simp [residualLabel]))
    | succ t ih =>
      intro ht
      let j : Fin (2 * s) := ⟨t, by omega⟩
      have hj := hstep j
      change digitWireStep hp offset t (σ j) (q j.castSucc) (q j.succ) at hj
      have hprev : q j.castSucc = residualLabel d p (checkerboardDigitsBefore offset t) a :=
        ih (by omega)
      rw [checkerboardDigitsBefore_succ]
      unfold digitWireStep at hj
      by_cases he : t % 2 = offset.val
      · rw [ite_eq_left he] at hj ⊢
        rw [show (⟨t + 1, ht⟩ : Fin (2 * s + 1)) = j.succ from rfl, hj.2, hprev,
          emitDigit_residual]
      · rw [ite_eq_right he] at hj ⊢
        exact hj.trans (by simpa only [Nat.add_zero] using hprev)
  exact h i.val i.isLt

/-- After the prescribed number of digits, the residual label is zero at the inner end. -/
theorem digitRelay_last_eq_zero {p d : ℕ} [NeZero d] (hp : 2 ≤ p) (offset : Fin 2)
    (a : Fin d) (q : Fin (2 * Nat.clog p d + 1) → Fin d)
    (σ : Fin (2 * Nat.clog p d) → Fin p) (h0 : q 0 = a)
    (hstep : ∀ t : Fin (2 * Nat.clog p d), digitWireStep (by omega) offset t.val (σ t)
      (q t.castSucc) (q t.succ)) :
    q (Fin.last (2 * Nat.clog p d)) = 0 := by
  rw [digitRelay_eq_residual (by omega) offset a q σ h0 hstep, Fin.val_last,
    checkerboardDigitsBefore_evenEnd]
  exact Fin.ext (residualLabel_final hp a)

/-- Every emitting vertex contains its intended digit. -/
theorem digitRelay_emit_eq_digit {p d : ℕ} (hp : 2 ≤ p) (offset : Fin 2)
    (a : Fin d) (q : Fin (2 * Nat.clog p d + 1) → Fin d)
    (σ : Fin (2 * Nat.clog p d) → Fin p) (h0 : q 0 = a)
    (hstep : ∀ t : Fin (2 * Nat.clog p d), digitWireStep (by omega) offset t.val (σ t)
      (q t.castSucc) (q t.succ)) (i : Fin (Nat.clog p d)) :
    σ ⟨2 * i.val + offset.val, by have := i.isLt; have := offset.isLt; omega⟩ =
      encodedDigits hp a i := by
  let t : Fin (2 * Nat.clog p d) := ⟨2 * i.val + offset.val, by
    have := i.isLt
    have := offset.isLt
    omega⟩
  have ht := hstep t
  have he : t.val % 2 = offset.val := by dsimp [t]; have := offset.isLt; omega
  unfold digitWireStep at ht
  rw [ite_eq_left he] at ht
  rw [ht.1, digitRelay_eq_residual (by omega) offset a q σ h0 hstep]
  change (emitDigit _ (residualLabel d p (checkerboardDigitsBefore offset (2 * i.val + offset.val)) a)).1 = _
  rw [checkerboardDigitsBefore_emit]
  rfl


/-- The depth of the given emission along a wire with the specified first-site offset. -/
def digitEmissionIndex (offset : Fin 2) {s : ℕ} (i : Fin s) : Fin (2 * s) :=
  ⟨2 * i.val + offset.val, by have := i.isLt; have := offset.isLt; omega⟩

/-- The unique state of a digit wire at all its edges, including the two terminal edges. -/
def digitRelayAssignment {p d : ℕ} (offset : Fin 2) (a : Fin d) :
    Fin (2 * Nat.clog p d + 1) → Fin d :=
  fun i ↦ residualLabel d p (checkerboardDigitsBefore offset i.val) a

@[simp] theorem digitRelayAssignment_zero {p d : ℕ} (offset : Fin 2) (a : Fin d) :
    digitRelayAssignment (p := p) offset a 0 = a := by
  unfold digitRelayAssignment
  rw [Fin.val_zero, checkerboardDigitsBefore_zero]
  exact Fin.ext (by simp [residualLabel])

@[simp] theorem digitRelayAssignment_last {p d : ℕ} [NeZero d]
    (hp : 2 ≤ p) (offset : Fin 2) (a : Fin d) :
    digitRelayAssignment (p := p) offset a (Fin.last (2 * Nat.clog p d)) = 0 := by
  unfold digitRelayAssignment
  rw [Fin.val_last, checkerboardDigitsBefore_evenEnd]
  exact Fin.ext (residualLabel_final hp a)

/-- Prescribing the correct physical digits gives a solution of every local wire constraint. -/
theorem digitRelayAssignment_step {p d : ℕ} (hp : 2 ≤ p) (offset : Fin 2) (a : Fin d)
    (σ : Fin (2 * Nat.clog p d) → Fin p)
    (hσ : ∀ i, σ (digitEmissionIndex offset i) = encodedDigits hp a i)
    (t : Fin (2 * Nat.clog p d)) :
    digitWireStep (by omega) offset t.val (σ t) (digitRelayAssignment offset a t.castSucc)
      (digitRelayAssignment offset a t.succ) := by
  unfold digitWireStep
  by_cases he : t.val % 2 = offset.val
  · rw [ite_eq_left he]
    let i : Fin (Nat.clog p d) := ⟨t.val / 2, by have := t.isLt; omega⟩
    have ht : digitEmissionIndex offset i = t := Fin.ext (by dsimp [digitEmissionIndex, i]; omega)
    constructor
    · rw [← ht, hσ]
      change encodedDigits hp a i =
        (emitDigit _ (residualLabel d p (checkerboardDigitsBefore offset (2 * i.val + offset.val)) a)).1
      rw [checkerboardDigitsBefore_emit]
      rfl
    · change residualLabel d p (checkerboardDigitsBefore offset (t.val + 1)) a =
        (emitDigit _ (residualLabel d p (checkerboardDigitsBefore offset t.val) a)).2
      rw [checkerboardDigitsBefore_succ, ite_eq_left he, emitDigit_residual]
  · rw [ite_eq_right he]
    change residualLabel d p (checkerboardDigitsBefore offset (t.val + 1)) a =
      residualLabel d p (checkerboardDigitsBefore offset t.val) a
    rw [checkerboardDigitsBefore_succ, ite_eq_right he, Nat.add_zero]

open scoped BigOperators Classical in
/-- Sum the allowed virtual assignments of a wire open at its entrance and inner end. -/
theorem digitRelay_contraction {p d : ℕ} [NeZero d] (hp : 2 ≤ p) (offset : Fin 2) (a b : Fin d)
    (σ : Fin (2 * Nat.clog p d) → Fin p) :
    (∑ q : Fin (2 * Nat.clog p d + 1) → Fin d,
      if q 0 = a ∧ q (Fin.last (2 * Nat.clog p d)) = b ∧
        (∀ t : Fin (2 * Nat.clog p d), digitWireStep (by omega) offset t.val (σ t) (q t.castSucc) (q t.succ))
      then (1 : ℂ) else 0) =
      if b = 0 ∧ (∀ i, σ (digitEmissionIndex offset i) = encodedDigits hp a i) then 1 else 0 := by
  classical
  let q₀ := digitRelayAssignment (p := p) offset a
  rw [Finset.sum_eq_single q₀]
  · split
    · next h =>
      have hb := digitRelay_last_eq_zero hp offset a q₀ σ h.1 h.2.2
      have hs (i : Fin (Nat.clog p d)) :
          σ (digitEmissionIndex offset i) = encodedDigits hp a i :=
        digitRelay_emit_eq_digit hp offset a q₀ σ h.1 h.2.2 i
      rw [ite_eq_left ⟨h.2.1.symm.trans hb, hs⟩]
    · next h =>
      apply (ite_eq_right ?_).symm
      intro hh
      apply h
      exact ⟨digitRelayAssignment_zero _ _, (digitRelayAssignment_last hp _ _).trans hh.1.symm,
        digitRelayAssignment_step hp _ _ _ hh.2⟩
  · intro q _ hq
    split
    · next h =>
      exact (hq (funext fun i ↦ digitRelay_eq_residual (by omega) offset a q σ h.1 h.2.2 i)).elim
    · rfl
  · simp

end PEPSProofs.GaugeGrouping

import PEPSProofs.CheckerboardDistanceInduction

/-! Compose site deletions into a finite continuation. Stopping rules
may send different branches back to the depth induction at different depths. -/

namespace PEPSProofs.ReadoutBorn

universe u

variable {State : Type u}

inductive CheckerboardContinuation (State : Type u) : State → Type u
  | stop (s : State) : CheckerboardContinuation State s
  | expand {s : State} (rule : CheckerboardDepthRule State)
      (next : ∀ i, CheckerboardContinuation State (rule.child i)) : CheckerboardContinuation State s

namespace CheckerboardContinuation

/-- Read a terminal price at depth zero and discount a continuation
once for every deletion between successive states. -/
noncomputable def price (ρ : ℝ) (charge : State → ℝ) {s : State} :
    CheckerboardContinuation State s → ℝ
  | .stop s => charge s
  | .expand R next => R.evaluate (fun i ↦ price ρ charge (next i) / ρ ^ R.steps i)

/-- Each internal node is an applicable deletion rule on the actual
squared errors at that depth and on that frontier. -/
def Valid (error : ℕ → State → ℝ) {s : State} :
    CheckerboardContinuation State s → ℕ → Prop
  | .stop _, _ => True
  | .expand R next, d =>
    (∀ i, R.steps i ≤ d) ∧
    error d s ≤ R.evaluate (fun i ↦ error (d - R.steps i) (R.child i)) ∧
    ∀ i, Valid error (next i) (d - R.steps i)

/-- A property of every terminal depth and frontier in the continuation. -/
def AtStops (P : ℕ → State → Prop) {s : State} :
    CheckerboardContinuation State s → ℕ → Prop
  | .stop s, d => P d s
  | .expand R next, d => ∀ i, AtStops P (next i) (d - R.steps i)

theorem atStops_of_forall_le {s : State} (T : CheckerboardContinuation State s)
    {P : ℕ → State → Prop} {d : ℕ} (h : ∀ k ≤ d, ∀ v, P k v) : T.AtStops P d := by
  induction T generalizing d with
  | stop s => exact h d le_rfl s
  | expand R next ih =>
    intro i
    exact ih i (fun k hk ↦ h k (hk.trans (Nat.sub_le _ _)))

/-- A finite certificate may discount each deletion more heavily than
the final radial factor. -/
theorem price_antitone_rate {s : State} (T : CheckerboardContinuation State s)
    (charge : State → ℝ) (hCharge : ∀ v, 0 ≤ charge v) {δ ρ : ℝ}
    (hδ : 0 < δ) (hRate : δ ≤ ρ) :
    0 ≤ T.price ρ charge ∧ T.price ρ charge ≤ T.price δ charge := by
  have hρ : 0 < ρ := hδ.trans_le hRate
  induction T with
  | stop s => exact ⟨hCharge s, le_rfl⟩
  | expand R next ih =>
    simp only [price]
    have hZero : R.evaluate (fun _ ↦ 0) = 0 := by
      simpa only [zero_mul] using R.evaluate_smul 0 le_rfl (fun _ ↦ 0)
    constructor
    · rw [← hZero]
      exact R.monotone_evaluate fun i ↦ div_nonneg (ih i).1 (pow_nonneg hρ.le _)
    · apply R.monotone_evaluate
      intro i
      exact (div_le_div_of_nonneg_right (ih i).2 (pow_nonneg hρ.le _)).trans
        (div_le_div_of_nonneg_left ((ih i).1.trans (ih i).2) (pow_pos hδ _)
          (pow_le_pow_left₀ hδ.le hRate _))

/-- A price computed with a depth discount bounds the error at the root
whenever the analytic update is valid and each terminal pays its charge. -/
theorem price_sound {s : State} (T : CheckerboardContinuation State s)
    (error : ℕ → State → ℝ) (charge : State → ℝ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    {d : ℕ} (hValid : T.Valid error d)
    (hStops : T.AtStops (fun k v ↦ error k v ≤ C * charge v * ρ ^ k) d) :
    error d s ≤ C * ρ ^ d * T.price ρ charge := by
  induction T generalizing d with
  | stop s =>
    change error d s ≤ C * charge s * ρ ^ d at hStops
    simpa only [price, mul_right_comm] using hStops
  | expand R next ih =>
    obtain ⟨hAvail, hRow, hNext⟩ := hValid
    let a := C * ρ ^ d
    have ha : 0 ≤ a := mul_nonneg hC (pow_nonneg hρ.le _)
    have hChild (i : Fin R.arity) :
        error (d - R.steps i) (R.child i) ≤
          a * ((next i).price ρ charge / ρ ^ R.steps i) := by
      refine (ih i (hNext i) (hStops i)).trans_eq ?_
      have hPow : ρ ^ d = ρ ^ (d - R.steps i) * ρ ^ R.steps i := by
        rw [← pow_add, Nat.sub_add_cancel (hAvail i)]
      dsimp only [a]
      rw [hPow]
      field_simp [(pow_pos hρ (R.steps i)).ne']
    exact (hRow.trans (R.monotone_evaluate hChild)).trans_eq
      (R.evaluate_smul a ha (fun i ↦ (next i).price ρ charge / ρ ^ R.steps i))

end CheckerboardContinuation

/-- Simultaneous depth induction from expanding continuations, including
those that stop at different types of frontier on different branches. -/
theorem checkerboard_exponential_decay_of_continuations
    (error : ℕ → State → ℝ) (charge : State → ℝ)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (base : ℕ)
    (hBase : ∀ d ≤ base, ∀ v, error d v ≤ C * charge v * ρ ^ d)
    (hStep : ∀ d > base, ∀ v,
      ∃ (R : CheckerboardDepthRule State) (next : ∀ i, CheckerboardContinuation State (R.child i)),
        let T : CheckerboardContinuation State v := .expand R next
        T.Valid error d ∧ T.price ρ charge ≤ charge v) :
    ∀ d v, error d v ≤ C * charge v * ρ ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v
    by_cases h : d ≤ base
    · exact hBase d h v
    obtain ⟨R, next, hValid, hPrice⟩ := hStep d (lt_of_not_ge h) v
    let T : CheckerboardContinuation State v := .expand R next
    have hAvail (i : Fin R.arity) : R.steps i ≤ d := hValid.1 i
    have hStops : T.AtStops (fun k s ↦ error k s ≤ C * charge s * ρ ^ k) d := by
      intro i
      apply (next i).atStops_of_forall_le
      intro k hk s
      have hLt : d - R.steps i < d := by have := R.steps_pos i; have := hAvail i; omega
      exact ih k (hk.trans_lt hLt) s
    have hRoot := T.price_sound error charge hC hρ hValid hStops
    simpa only [mul_right_comm] using
      hRoot.trans (mul_le_mul_of_nonneg_left hPrice (mul_nonneg hC (pow_nonneg hρ.le _)))

end PEPSProofs.ReadoutBorn

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Distance induction for the white-generation, mixed-frontier, and
isolated-star rules. A rule can call terminal states at different depths. -/

namespace PEPSProofs.ReadoutBorn

/-- A local rule on squared errors. All children advance the recursion.
The estimate may use Cauchy--Schwarz terms in addition to linear terms,
so it suffices that evaluation is monotone and positively homogeneous. -/
structure CheckerboardDepthRule (State : Type*) where
  arity : ℕ
  child : Fin arity → State
  steps : Fin arity → ℕ
  steps_pos : ∀ i, 0 < steps i
  evaluate : (Fin arity → ℝ) → ℝ
  monotone_evaluate : Monotone evaluate
  evaluate_smul : ∀ (c : ℝ), 0 ≤ c → ∀ w, evaluate (fun i ↦ c * w i) = c * evaluate w

namespace CheckerboardDepthRule

variable {State : Type*}

private theorem clipped_mul (c x : ℝ) (hc : 0 ≤ c) : max 0 (c * x) = c * max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (mul_nonneg hc hx), max_eq_right hx]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hx)),
      max_eq_left (le_of_not_ge hx), mul_zero]

/-- A deletion update with two weighted child sums. The clipping has no
effect on the squared-error inputs and keeps the expression monotone on
all real vectors. -/
noncomputable def quadratic {n : ℕ} (child : Fin n → State) (steps : Fin n → ℕ)
    (hSteps : ∀ i, 0 < steps i) (v u : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i) {A B G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) : CheckerboardDepthRule State where
  arity := n
  child := child
  steps := steps
  steps_pos := hSteps
  evaluate e :=
    let V := max 0 (∑ i, v i * e i)
    let U := max 0 (∑ i, u i * e i)
    A * V + B * U + G * Real.sqrt (V * U)
  monotone_evaluate := by
    intro x y hxy
    have hsum (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
        max 0 (∑ i, a i * x i) ≤ max 0 (∑ i, a i * y i) :=
      max_le_max le_rfl (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (ha i))
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hsum v hv) hA) (mul_le_mul_of_nonneg_left (hsum u hu) hB))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul (hsum v hv) (hsum u hu) (le_max_left _ _) (le_max_left _ _))) hG)
  evaluate_smul := by
    intro c hc e
    have hf (a : Fin n → ℝ) : (∑ i, a i * (c * e i)) = c * ∑ i, a i * e i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hf, clipped_mul _ _ hc]
    let V := max 0 (∑ i, v i * e i)
    let U := max 0 (∑ i, u i * e i)
    change A * (c * V) + B * (c * U) + G * √((c * V) * (c * U)) =
      c * (A * V + B * U + G * √(V * U))
    rw [show (c * V) * (c * U) = (c * c) * (V * U) by ring,
      Real.sqrt_mul (mul_nonneg hc hc), Real.sqrt_mul_self hc]
    ring

/-- On nonnegative terminal errors the quadratic rule has exactly the
manuscript's deletion formula. -/
theorem quadratic_evaluate {n : ℕ} (child : Fin n → State) (steps : Fin n → ℕ)
    (hSteps : ∀ i, 0 < steps i) (v u : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i) {A B G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) :
    (quadratic child steps hSteps v u hv hu hA hB hG).evaluate e =
      A * (∑ i, v i * e i) + B * (∑ i, u i * e i) + G * √((∑ i, v i * e i) * (∑ i, u i * e i)) := by
  simp only [quadratic, max_eq_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (he i)),
    max_eq_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (he i))]

/-- A rule that pays at most `lambda` of the parent charge in at most
`m` steps also pays the depth-discounted charge when `lambda ≤ rho^m`. -/
theorem discounted_le_of_uniform (R : CheckerboardDepthRule State)
    (charge : State → ℝ) (hCharge : ∀ s, 0 ≤ charge s) (s : State) (m : ℕ)
    (hSteps : ∀ i, R.steps i ≤ m)
    {ρ lambda : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hPay : lambda ≤ ρ ^ m)
    (hRule : R.evaluate (fun i ↦ charge (R.child i)) ≤ lambda * charge s) :
    R.evaluate (fun i ↦ charge (R.child i) / ρ ^ R.steps i) ≤ charge s := by
  let a := ρ ^ m
  have ha : 0 < a := pow_pos hρ m
  have hMono : (fun i ↦ charge (R.child i) / ρ ^ R.steps i) ≤
      (fun i ↦ a⁻¹ * charge (R.child i)) := by
    intro i
    change charge (R.child i) / ρ ^ R.steps i ≤ a⁻¹ * charge (R.child i)
    rw [mul_comm a⁻¹, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hCharge (R.child i)) ha
      (pow_le_pow_of_le_one hρ.le hρ₁ (hSteps i))
  calc
    _ ≤ R.evaluate (fun i ↦ a⁻¹ * charge (R.child i)) := R.monotone_evaluate hMono
    _ = a⁻¹ * R.evaluate (fun i ↦ charge (R.child i)) :=
      R.evaluate_smul _ (inv_nonneg.mpr ha.le) _
    _ ≤ a⁻¹ * (a * charge s) :=
      mul_le_mul_of_nonneg_left
        (hRule.trans (mul_le_mul_of_nonneg_right hPay (hCharge s))) (inv_nonneg.mpr ha.le)
    _ = _ := inv_mul_cancel_left₀ ha.ne' _

end CheckerboardDepthRule

/-- Simultaneously propagate all product and star charges. The numerical
condition already includes the depth discount of each terminal child. -/
theorem checkerboard_exponential_decay_of_depth_rules
    {State : Type*} (error : ℕ → State → ℝ) (charge : State → ℝ)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (base : ℕ)
    (hBase : ∀ d ≤ base, ∀ s, error d s ≤ C * charge s * ρ ^ d)
    (hStep : ∀ d > base, ∀ s, ∃ R : CheckerboardDepthRule State,
      (∀ i, R.steps i ≤ d) ∧
      error d s ≤ R.evaluate (fun i ↦ error (d - R.steps i) (R.child i)) ∧
      R.evaluate (fun i ↦ charge (R.child i) / ρ ^ R.steps i) ≤ charge s) :
    ∀ d s, error d s ≤ C * charge s * ρ ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s
    by_cases hd : d ≤ base
    · exact hBase d hd s
    obtain ⟨R, hAvail, hError, hPrice⟩ := hStep d (lt_of_not_ge hd) s
    let m := C * ρ ^ d
    have hm : 0 ≤ m := mul_nonneg hC (pow_nonneg hρ.le _)
    have hMono : (fun i ↦ error (d - R.steps i) (R.child i)) ≤
        (fun i ↦ m * (charge (R.child i) / ρ ^ R.steps i)) := by
      intro i
      have hi : d - R.steps i < d := by have := R.steps_pos i; have := hAvail i; omega
      refine (ih _ hi (R.child i)).trans_eq ?_
      have he : ρ ^ d = ρ ^ (d - R.steps i) * ρ ^ R.steps i := by
        rw [← pow_add, Nat.sub_add_cancel (hAvail i)]
      dsimp only [m]
      rw [he]
      field_simp [(pow_pos hρ (R.steps i)).ne']
    calc
      _ ≤ R.evaluate (fun i ↦ error (d - R.steps i) (R.child i)) := hError
      _ ≤ R.evaluate (fun i ↦ m * (charge (R.child i) / ρ ^ R.steps i)) :=
        R.monotone_evaluate hMono
      _ = m * R.evaluate (fun i ↦ charge (R.child i) / ρ ^ R.steps i) :=
        R.evaluate_smul m hm _
      _ ≤ m * charge s := mul_le_mul_of_nonneg_left hPrice hm
      _ = _ := by dsimp only [m]; ring

/-- The same radial factor pays for the four-step white generation and
the one-step mixed comparison. A star certificate may use the smaller
factor `.995` at each of its continuations. -/
theorem checkerboard_distance_rate_cert :
    (9999 / 10000 : ℝ) < (99999 / 100000 : ℝ) ^ (4 : ℕ) ∧
      (199 / 200 : ℝ) < (99999 / 100000 : ℝ) ∧ (99999 / 100000 : ℝ) < 1 := by
  norm_num

end PEPSProofs.ReadoutBorn

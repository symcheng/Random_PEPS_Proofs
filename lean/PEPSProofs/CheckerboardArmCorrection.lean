import PEPSProofs.CheckerboardWhiteGenerationMinkowski

/-! A change to the last matrix weights leaves every earlier scalar exit unchanged. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
universe u v

variable {State : ℕ → Type u} (r : BlackArmTree.{u, v} State)
  (extra : ∀ n x, r.Choice n x → ℝ) (hn : ∀ n x a, 0 ≤ extra n x a)
  (hz : ∀ n x a, extra (n + 1) x a = 0)

def cbArmAdjusted : BlackArmTree.{u, v} State :=
  { r with
    weight := fun n x a ↦ r.weight n x a + extra n x a
    weight_nonneg := fun n x a ↦ add_nonneg (r.weight_nonneg n x a) (hn n x a) }

include hz in
theorem cbArm_adjusted_pull (n : ℕ) (x : State (n + 2)) (f : State (n + 1) → ℝ) :
    (cbArmAdjusted r extra hn).pullback (n + 1) x f = r.pullback (n + 1) x f := by
  change (∑ a : r.Choice (n + 1) x, (r.weight (n + 1) x a + extra (n + 1) x a) *
    f (r.next (n + 1) x a)) = _
  simp only [hz, add_zero]
  rfl

include hz in
theorem cbArm_adjusted_scalar (n : ℕ) (x : State n) (j : Fin n) :
    (cbArmAdjusted r extra hn).scalarMass n x j = r.scalarMass n x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [BlackArmTree.scalarMass, Fin.cases_zero]
      rfl
    · cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        simp only [BlackArmTree.scalarMass, Fin.cases_succ, cbArm_adjusted_pull r extra hn hz]
        exact congrArg (r.pullback (n + 1) x) (funext fun y ↦ ih y i)

def cbArmLastCost (x : State 1) := ∑ a, extra 0 x a * r.terminal (r.next 0 x a)

theorem cbArm_adjusted_one (x : State 1) :
    (cbArmAdjusted r extra hn).matrixMass 1 x = r.matrixMass 1 x + cbArmLastCost r extra x := by
  change (∑ a : r.Choice 0 x, (r.weight 0 x a + extra 0 x a) * r.terminal (r.next 0 x a)) = _
  simp only [add_mul, Finset.sum_add_distrib]
  rfl

include hz in
theorem cbArm_adjusted_matrix (k : ℕ) (x : State (1 + k)) :
    (cbArmAdjusted r extra hn).matrixMass (1 + k) x =
      r.matrixMass (1 + k) x + r.prefixMass 1 k x (cbArmLastCost r extra) := by
  induction k with
  | zero =>
    rw [BlackArmTree.prefixMass_zero]
    exact cbArm_adjusted_one r extra hn x
  | succ k ih =>
    rw [BlackArmTree.prefixMass_succ]
    change (cbArmAdjusted r extra hn).pullback (1 + k) x
      ((cbArmAdjusted r extra hn).matrixMass (1 + k)) =
        r.pullback (1 + k) x (r.matrixMass (1 + k)) + _
    have hp (n : ℕ) (h : 0 < n) (y : State (n + 1)) (f : State n → ℝ) :
        (cbArmAdjusted r extra hn).pullback n y f = r.pullback n y f := by
      cases n with
      | zero => omega
      | succ n => exact cbArm_adjusted_pull r extra hn hz n y f
    rw [hp _ (by omega)]
    simp only [BlackArmTree.pullback, ih, mul_add, Finset.sum_add_distrib]

include hz in
theorem cbArm_corrected_minkowski (cost : ∀ n, State n → ℝ)
    (ht : ∀ x, cost 0 x ≤ r.terminal x)
    (hs : ∀ n x, cost (n + 1) x ≤
      (Real.sqrt ((cbArmAdjusted r extra hn).pullback n x (cost n)) + Real.sqrt (r.scalar n x)) ^ 2)
    (k : ℕ) (x : State (1 + k)) :
    cost (1 + k) x ≤
      (Real.sqrt (r.matrixMass (1 + k) x + r.prefixMass 1 k x (cbArmLastCost r extra)) +
        ∑ j, Real.sqrt (r.scalarMass (1 + k) x j)) ^ 2 := by
  have h := (cbArmAdjusted r extra hn).cost_le_nested_minkowski cost ht hs (1 + k) x
  rwa [cbArm_adjusted_matrix r extra hn hz,
    show (cbArmAdjusted r extra hn).scalarMass (1 + k) x = r.scalarMass (1 + k) x from
      funext (cbArm_adjusted_scalar r extra hn hz _ x)] at h

end PEPSProofs.ReadoutBorn

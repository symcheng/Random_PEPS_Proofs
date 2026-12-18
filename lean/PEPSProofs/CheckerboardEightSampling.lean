import PEPSProofs.CheckerboardEightComponent
import PEPSProofs.CheckerboardDirectStep
import PEPSProofs.CheckerboardJointSampling

/-! Keep the prescribed checkerboard phase through the history sum. The remaining
geometric estimate is uniform in the torus, color, root and truncation radius. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory
open scoped ENNReal
open TNLean.PEPS (TorusVertex torusGraph)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Only the window in which the sampler uses the ball requires a tail estimate. -/
def Tail (A ρ : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2)
    (v : TorusVertex n n) (r : ℕ), checkerboardUseBall n r →
    (∑ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v r) v,
      shapeCharge he phase S) ≤ A * ρ ^ r

theorem sum_moments (hs : Checked) (ht : SmallChecked) (hD : 8 ≤ D)
    {A ρ : ℝ} (tail : Tail A ρ) (he : 2 ∣ L) (phase : ZMod 2)
    (H : Finset TV) (y : H → Fin 2) (v : TV) (r : ℕ) (hr : checkerboardUseBall L r)
    (hf : v ∉ H) (hK : insert v H ⊆ permitted he phase) :
    ∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v,
      CheckerboardDirect.moment D H y v r 0 1 S ≤ ENNReal.ofReal (startCost D * A * ρ ^ r) := by
  refine (Finset.sum_le_sum fun S hS ↦ component_of_tables hs ht hD
    (le_trans (by decide : 4 ≤ 100) hr.1) he phase H y v r 0 hf hK S hS).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦
    mul_nonneg (startCost_pos D).le (shape_pos he phase S).le), ← Finset.mul_sum, mul_assoc (startCost D)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (tail L he phase v r hr) (startCost_pos D).le)

theorem step (hs : Checked) (ht : SmallChecked) (hD : 8 ≤ D)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (tail : Tail A ρ)
    (he : 2 ∣ L) (phase : ZMod 2) (r : ℕ) (hr : checkerboardUseBall L r) :
    CheckerboardBallStepBound L D 2 {v | checkerboardSevenBlack he phase v = true} r
      (startCost D * A * ρ ^ r) := by
  intro H v hH hv hf
  have hK : insert v H ⊆ permitted he phase := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact hv
    exact hH h
  have hd : D ≠ 0 := by omega
  have hM := (mul_pos (mul_pos (startCost_pos D) hA) (pow_pos hρ r)).le
  rw [checkerboardBallMask, ite_eq_left hr, integral_finsetSum _ (fun y _ ↦
    checkerboardFrozenHistoryError_integrable (G := Γ) hd H y v hf (torusPrefixBall v r))]
  refine le_trans (Finset.sum_le_sum (fun y _ ↦
    CheckerboardDirect.history_mean hd H y v hf r (s := 1) zero_lt_one le_rfl hM
      (sum_moments hs ht hD tail he phase H y v r hr hf hK))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem joint_of_tail (hs : Checked) (ht : SmallChecked) (hD : 8 ≤ D)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (tail : Tail A ρ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  have hC := mul_pos (startCost_pos D) hA
  have hβ := neg_pos.mpr (Real.log_neg hρ hρ₁)
  refine ⟨startCost D * A, -Real.log ρ, hC, hβ, ?_⟩
  intro n _ _ _ he phase
  refine checkerboard_joint_of_step (by omega) hC hβ ?_
  rw [neg_neg, Real.exp_log hρ]
  exact step hs ht hD hA hρ tail he phase

end PEPSProofs.ReadoutBorn.CheckerboardEight

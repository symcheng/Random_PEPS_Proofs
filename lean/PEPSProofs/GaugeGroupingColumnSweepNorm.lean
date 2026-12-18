import PEPSProofs.GaugeGroupingColumnSweep

/-! A bounded number of exceptional columns does not grow with corridor width. -/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {H V P : Type*} [Fintype H] [Fintype V] [Fintype P] [DecidableEq H] [DecidableEq V] [DecidableEq P]

private def columnSweepEnvelope (K u : ℝ) {n : ℕ} (special : Fin n → Bool) : ℝ :=
  (2*K)^(∑ j, if special j then 1 else 0 : ℕ) * (1+K*u)^n

/-- The actual rectangular sweep admits an operator-norm perturbation bound.
Each ordinary column contributes only a (1+Ku) multiplier. -/
theorem gaugeColumnSweep_perturbation [Nonempty H] (K u : ℝ) (hK : 1 ≤ K) (hu : 0 ≤ u) :
    ∀ (n : ℕ) (A B : Fin n → Matrix (H × P) (H × V) ℂ) (special : Fin n → Bool),
    (∀ j, ‖A j‖ ≤ if special j then K else 1) →
    (∀ j, ‖B j - A j‖ ≤ K*u) →
    ‖gaugeColumnSweep n B‖ ≤ (2*K)^(∑ j, if special j then 1 else 0 : ℕ) * (1+K*u)^n ∧
    ‖gaugeColumnSweep n B - gaugeColumnSweep n A‖ ≤
      n*(K*u)*(2*K)^(∑ j, if special j then 1 else 0 : ℕ)*(1+K*u)^n := by
  have hpos : 0 ≤ K*u := mul_nonneg (by linarith) hu
  intro n
  induction n with
  | zero =>
    intro A B special _ _
    constructor
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one, gaugeColumnSweep]
      exact (Matrix.l2_opNorm_reindex_le _ _ _).trans_eq norm_one
    · simp [gaugeColumnSweep]
  | succ n ih =>
    intro A B special hA hB
    let a := A (Fin.last n)
    let b := B (Fin.last n)
    let T := gaugeColumnSweep n (fun j ↦ A j.castSucc)
    let U := gaugeColumnSweep n (fun j ↦ B j.castSucc)
    let C := if special (Fin.last n) then 2*K*(1+K*u) else 1+K*u
    let E := columnSweepEnvelope K u (fun j ↦ special j.castSucc)
    have hC : 1 ≤ C := by
      cases hs : special (Fin.last n) <;> simp [C,hs] <;> nlinarith
    have ha : ‖a‖ ≤ C := by
      have hh := hA (Fin.last n)
      cases hs : special (Fin.last n) <;> simp [C,hs] at hh ⊢ <;> nlinarith
    have hb : ‖b‖ ≤ C := by
      have hh := hA (Fin.last n)
      have h := norm_sub_norm_le b a
      have h' : ‖b-a‖ ≤ K*u := hB (Fin.last n)
      cases hs : special (Fin.last n) <;> simp [C,hs] at hh ⊢ <;> nlinarith
    obtain ⟨hU,hD⟩ := ih (fun j ↦ A j.castSucc) (fun j ↦ B j.castSucc)
      (fun j ↦ special j.castSucc) (fun j ↦ hA j.castSucc) (fun j ↦ hB j.castSucc)
    have hU' : ‖U‖ ≤ E := hU
    have hD' : ‖U-T‖ ≤ n*(K*u)*E := by
      unfold E columnSweepEnvelope T U
      simpa only [mul_assoc] using hD
    have hE : 0 ≤ E := (norm_nonneg U).trans hU'
    have htotal : (2*K)^(∑ j, if special j then 1 else 0 : ℕ) * (1+K*u)^(n+1) = C*E := by
      rw [Fin.sum_univ_castSucc, pow_add, pow_succ]
      cases hs : special (Fin.last n) <;> simp [columnSweepEnvelope, C, E, hs] <;> ring
    constructor
    · change ‖appendGaugeColumn U b‖ ≤ _
      rw [htotal]
      exact (norm_appendGaugeColumn_le U b).trans (mul_le_mul hb hU' (norm_nonneg U) (by linarith))
    · change ‖appendGaugeColumn U b - appendGaugeColumn T a‖ ≤ _
      rw [appendGaugeColumn_difference]
      have hsmall : ‖b-a‖ ≤ K*u := hB (Fin.last n)
      calc
        _ ≤ ‖appendGaugeColumn U (b-a)‖ + ‖appendGaugeColumn (U-T) a‖ := norm_add_le _ _
        _ ≤ (K*u)*E + C*(n*(K*u)*E) := add_le_add
          ((norm_appendGaugeColumn_le U (b-a)).trans
            (mul_le_mul hsmall hU' (norm_nonneg _) hpos))
          ((norm_appendGaugeColumn_le (U-T) a).trans
            (mul_le_mul ha hD' (norm_nonneg _) (by linarith)))
        _ ≤ C*((K*u)*E) + C*(n*(K*u)*E) := add_le_add
          (le_mul_of_one_le_left (mul_nonneg hpos hE) hC) le_rfl
        _ = ((n+1 : ℕ) : ℝ) * (K*u) * (C*E) := by
          push_cast
          ring
        _ = _ := by rw [← htotal]; ring

end PEPSProofs.GaugeGrouping

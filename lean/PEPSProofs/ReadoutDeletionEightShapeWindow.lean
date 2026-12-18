import PEPSProofs.ReadoutDeletionEightShapeSum

/-! The passage from the local window inequality to the D=6 pointwise
shape estimate. The exact finite window and counting certificates are
separate inputs. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The scalar comparison from `six_observable_check.py`. -/
theorem readoutEight_windowBase_lt :
    (99 / 100 : ℝ) * Real.exp (25 / 1000000) < 990025 / 1000000 := by
  have hExp := Real.add_one_le_exp (-(25 / 1000000 : ℝ))
  rw [Real.exp_neg] at hExp
  have hInv : Real.exp (25 / 1000000) ≤ (1 - 25 / 1000000 : ℝ)⁻¹ := by
    apply (le_inv_comm₀ (Real.exp_pos _) (by norm_num)).2
    simpa [sub_eq_neg_add] using hExp
  calc
    _ ≤ (99 / 100 : ℝ) * (1 - 25 / 1000000 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hInv (by norm_num)
    _ < _ := by norm_num

/-- The finite local inequality is summed only over windows meeting the
closed neighborhood. The occupied centers form a subset of those windows. -/
theorem readoutEight_sum_window_residual_le
    {X : Type*} [DecidableEq X] (S active : Finset X) (hSA : S ⊆ active)
    (hactive : active.card ≤ 25 * S.card) (residual : X → ℝ)
    (hlocal : ∀ x ∈ active, residual x ≤
      (if x ∈ S then Real.log (99 / 100) else 0) + 1 / 1000000) :
    ∑ x ∈ active, residual x ≤
      (S.card : ℝ) * (Real.log (99 / 100) + 25 / 1000000) := by
  have hIndicator :
      (∑ x ∈ active, if x ∈ S then Real.log (99 / 100) else 0) =
        (S.card : ℝ) * Real.log (99 / 100) := by
    rw [← Finset.sum_filter]
    have hFilter : active.filter (· ∈ S) = S := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSA h, h⟩⟩
    rw [hFilter]
    simp
  have hCard : (active.card : ℝ) ≤ 25 * (S.card : ℝ) := by exact_mod_cast hactive
  calc
    _ ≤ ∑ x ∈ active, ((if x ∈ S then Real.log (99 / 100) else 0) + 1 / 1000000) :=
      Finset.sum_le_sum hlocal
    _ = (S.card : ℝ) * Real.log (99 / 100) + (active.card : ℝ) * (1 / 1000000) := by
      simp [Finset.sum_add_distrib, hIndicator]
    _ ≤ _ := by linarith

/-- Two translates of the same strip potential give zero total correction. -/
theorem readoutEight_sum_strip_difference {X : Type*} [Fintype X]
    (shift : X ≃ X) (potential : X → ℝ) :
    ∑ x, (potential x - potential (shift x)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp shift potential, sub_self]

/-- From the window scores and the Euler upper bound to the original
pointwise shape inequality. Here `balance` is the total Euler contribution
(4(χ+n₄)); the strip coboundary has canceled before `hdecompose`. -/
theorem readoutEight_majorant_of_window_residual
    {X : Type*} [DecidableEq X] (S active : Finset X) (hSA : S ⊆ active)
    (hactive : active.card ≤ 25 * S.card) (residual : X → ℝ)
    (hlocal : ∀ x ∈ active, residual x ≤
      (if x ∈ S then Real.log (99 / 100) else 0) + 1 / 1000000)
    {L : ℕ} {C H weight balance : ℝ} (hC : 0 < C) (hH : 0 < H)
    (mass : Fin 3 → ℝ) (hmass : ∀ i, 0 < mass i) (hbalance : balance ≤ 8)
    (hdecompose :
      Real.log weight -
        (∑ i, readoutEightShapeExponent i * Real.log (mass i)) ≤
          Real.log C + (S.card : ℝ) * ((L : ℝ)⁻¹ * Real.log H) +
            (1037576 / 10000000) * balance + ∑ x ∈ active, residual x) :
    weight ≤ (C * Real.exp (8 * (1037576 / 10000000))) *
      ((990025 / 1000000) * H ^ ((L : ℝ)⁻¹)) ^ S.card *
        ∏ i, mass i ^ readoutEightShapeExponent i := by
  by_cases hweight : 0 < weight
  · have hResidual := readoutEight_sum_window_residual_le S active hSA hactive residual hlocal
    have hBase : Real.log (99 / 100) + 25 / 1000000 ≤ Real.log (990025 / 1000000) := by
      rw [← Real.log_exp (25 / 1000000),
        ← Real.log_mul (by norm_num : (99 / 100 : ℝ) ≠ 0) (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) readoutEight_windowBase_lt.le
    have hLog := mul_le_mul_of_nonneg_left hBase (Nat.cast_nonneg (α := ℝ) S.card)
    have hEuler := mul_le_mul_of_nonneg_left hbalance
      (by norm_num : 0 ≤ (1037576 / 10000000 : ℝ))
    have hProduct : 0 < ∏ i, mass i ^ readoutEightShapeExponent i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hmass i) _
    have hRate : 0 < (990025 / 1000000 : ℝ) * H ^ ((L : ℝ)⁻¹) := by positivity
    have hConstant : 0 < C * Real.exp (8 * (1037576 / 10000000)) := by positivity
    apply (Real.log_le_log_iff hweight
      (mul_pos (mul_pos hConstant (pow_pos hRate _)) hProduct)).mp
    rw [Real.log_mul (mul_pos hConstant (pow_pos hRate _)).ne' hProduct.ne',
      Real.log_mul hConstant.ne' (pow_pos hRate _).ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, Real.log_mul (by norm_num : (990025 / 1000000 : ℝ) ≠ 0)
        (Real.rpow_pos_of_pos hH _).ne', Real.log_rpow hH,
      Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hmass i) _).ne')]
    simp only [Real.log_rpow (hmass _)]
    linarith
  · have hProduct : 0 ≤ ∏ i, mass i ^ readoutEightShapeExponent i :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hmass i).le _
    exact (le_of_not_gt hweight).trans (mul_nonneg (by positivity) hProduct)

end PEPSProofs.ReadoutBorn

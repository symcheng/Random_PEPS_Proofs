import PEPSProofs.CheckerboardSevenBondRowCheck

/-! A diagonal row certificate controls two distinct parent spins by weighted
Cauchy–Schwarz. The row pays one opposite-color gauge per incoming edge. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable (g : GaugeTable) (c : Bool) (d : ℕ)

def factorAt (g : GaugeTable) (c : Bool) (d i : ℕ) (y : WickEightSpin) : ℚ :=
  rowFactor c d i (wickSpinLength y) (gauge g c y)

theorem factorAt_nonneg (i : ℕ) (hg : ∀ a, 0 < g c a)
    {y : WickEightSpin} (hy : y ∈ wickEightSpinStates) :
    0 ≤ factorAt g c d i y := by
  have hp := gauge_pos g c hg hy
  unfold factorAt rowFactor
  positivity

theorem pairedRows_le (hg : ∀ k a, 0 < g k a) {t : ℕ}
    (ht : ∀ a, rowCheck g c d 2 t a)
    {x z : WickEightSpin} (hx : x ∈ wickEightSpinStates) (hz : z ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates, factorAt g c d 2 y * (kernelValue 7 x y * kernelValue 7 z y)) ≤
      (t : ℚ) / 10000000 * (gauge g (!c) x * gauge g (!c) z) := by
  let f (v y : WickEightSpin) := factorAt g c d 2 y * kernelValue 7 v y ^ 2
  have hf (v y : WickEightSpin) (hy : y ∈ wickEightSpinStates) : 0 ≤ f v y :=
    mul_nonneg (factorAt_nonneg g c d 2 (hg c) hy) (sq_nonneg _)
  have hx' := gauge_pos g (!c) (hg _) hx
  have hz' := gauge_pos g (!c) (hg _) hz
  have hr := (all_rowChecks_iff g c d 2 t).mp ht
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ markedRow g c d 2 x * markedRow g c d 2 z :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (hf x) (hf z)
        (fun y _ ↦ le_of_eq (by unfold factorAt; ring))
    _ ≤ _ := by
      refine (mul_le_mul (hr x hx) (hr z hz) (Finset.sum_nonneg (hf z)) (by positivity)).trans_eq ?_
      ring

theorem parentSum_le {A : Type*} (P : Finset A) (σ : A → WickEightSpin)
    (hg : ∀ k a, 0 < g k a) (hP : (c, d, P.card) ∈ spinColumns)
    {t : ℕ} (ht : ∀ a, rowCheck g c d P.card t a)
    (hσ : ∀ v ∈ P, σ v ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates,
      factorAt g c d P.card y * ∏ v ∈ P, kernelValue 7 (σ v) y) ≤
      (t : ℚ) / 10000000 * ∏ v ∈ P, gauge g (!c) (σ v) := by
  have hi := (mem_spinColumns c d P.card).mp hP
  by_cases h : P.card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have hs := (all_rowChecks_iff g c d P.card t).mp ht (σ v) (hσ v (by simp [hv]))
    rw [h] at hs ⊢
    rw [hv]
    simpa only [markedRow, factorAt, pow_one, Finset.prod_singleton] using hs
  have h₂ : P.card = 2 := by omega
  obtain ⟨v, w, hvw, he⟩ := Finset.card_eq_two.mp h₂
  have hv := hσ v (by simp [he])
  have hw := hσ w (by simp [he])
  rw [h₂] at ht ⊢
  rw [he]
  simpa only [Finset.prod_pair hvw] using pairedRows_le g c d hg ht hv hw

theorem parentSum_real {A : Type*} (P : Finset A) (σ : A → WickEightSpin)
    (hg : ∀ k a, 0 < g k a) (hP : (c, d, P.card) ∈ spinColumns)
    {t : ℕ} (ht : ∀ a, rowCheck g c d P.card t a)
    (hσ : ∀ v ∈ P, σ v ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates, ((spinDimension c : ℝ)⁻¹) ^ wickSpinLength y *
      ((7 : ℝ)⁻¹) ^ ((wickSpinLength y - 2) * (4 - d)) *
      (gauge g c y : ℝ) ^ (d - P.card) * ∏ v ∈ P, kernel 7 (σ v) y) ≤
      (t : ℝ) / 10000000 * ∏ v ∈ P, (gauge g (!c) (σ v) : ℝ) := by
  have he := kernel_value (D := 7)
  have h := (Rat.cast_le (K := ℝ)).mpr (parentSum_le g c d P σ hg hP ht hσ)
  unfold factorAt rowFactor at h
  push_cast at h
  simpa only [he] using h

theorem sitePrice_le {V : Type*} [LinearOrder V] (h : V → Option (Fin 2))
    {r v : V} (hv : v ≠ r) (hc : c = true → h v = none) (y : WickEightSpin) :
    sitePrice h r v y ≤ ((spinDimension c : ℝ)⁻¹) ^ wickSpinLength y := by
  cases c
  · simp only [sitePrice, spinDimension, Bool.false_eq_true, ite_false, Nat.cast_one,
      inv_one, one_pow]
    split
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    exact le_rfl
  simp [sitePrice, hv, hc rfl, spinDimension, one_div]

theorem boundary_power {y : WickEightSpin} (hy : y ∈ wickEightSpinStates) :
    kernel 7 y 1 ^ (4 - d) =
      ((7 : ℝ)⁻¹) ^ (2 * (4 - d)) * ((7 : ℝ)⁻¹) ^ ((wickSpinLength y - 2) * (4 - d)) := by
  have h₂ := wickEightSpinLength_two_le_of_mem hy
  rw [kernel_boundary _ _ (Or.inr rfl), show wickSpinLength (1 : WickEightSpin) = 0 by
    simp [wickSpinLength], Nat.add_zero, ← pow_mul, ← pow_add, ← Nat.add_mul,
    Nat.add_sub_of_le h₂]
  norm_num

/-- A nonroot spin pays the actual site price and all true boundary edges.
The remaining external factor is 7^(-2) per boundary edge before the fourth root. -/
theorem siteRow_le {V : Type*} [LinearOrder V] (h : V → Option (Fin 2))
    {r v : V} (hv : v ≠ r) (hc : c = true → h v = none)
    (P : Finset V) (σ : V → WickEightSpin)
    (hg : ∀ k a, 0 < g k a) (hP : (c, d, P.card) ∈ spinColumns)
    {t : ℕ} (ht : ∀ a, rowCheck g c d P.card t a)
    (hσ : ∀ w ∈ P, σ w ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates, sitePrice h r v y * kernel 7 y 1 ^ (4 - d) *
      (gauge g c y : ℝ) ^ (d - P.card) * ∏ w ∈ P, kernel 7 (σ w) y) ≤
      ((7 : ℝ)⁻¹) ^ (2 * (4 - d)) *
      ((t : ℝ) / 10000000 * ∏ w ∈ P, (gauge g (!c) (σ w) : ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (parentSum_real g c d P σ hg hP ht hσ) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hp : 0 < (gauge g c y : ℝ) := Rat.cast_pos.mpr (gauge_pos g c (hg _) hy)
  have hw : 0 ≤ ∏ w ∈ P, kernel 7 (σ w) y :=
    Finset.prod_nonneg fun _ _ ↦ kernel_nonneg _ _
  rw [boundary_power d hy]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sitePrice_le c h hv hc y) (by positivity)) (by positivity)) hw) ?_
  exact le_of_eq (by ring)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

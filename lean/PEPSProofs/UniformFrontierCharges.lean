import PEPSProofs.LargeBondFrontierCertificate

/-! The local charges decrease as the number of bath rows grows. -/

namespace PEPSProofs.UniformFrontier

private theorem bathRows_ge_physical {D p : ℕ} (hD : 2 ≤ D) (c : ℕ) :
    (p : ℚ) ≤ bathRows D p c :=
  le_mul_of_one_le_right (Nat.cast_nonneg p) (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega)))

theorem allRows_gt_two {D p o : ℕ} (hD : 2 ≤ D) (hp : 2 ≤ p) (ho : 0 < o) (c : ℕ) :
    2 < allRows D p o c := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hD' : (2 : ℚ) ≤ D := by exact_mod_cast hD
  have ha := hp'.trans (bathRows_ge_physical hD (p := p) c)
  have hb : (2 : ℚ) ≤ (D : ℚ) ^ o := hD'.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ D) ho)
  have h : (2 : ℚ) * 2 ≤ bathRows D p c * (D : ℚ) ^ o := by gcongr
  exact (by norm_num : (2 : ℚ) < 2 * 2).trans_le h

private theorem haar_rewrite {D p o c : ℕ} (hk : 2 < allRows D p o c) :
    haar D p o c = ((D : ℚ) ^ 2 - 1) ^ o / ((D : ℚ) ^ o * (allRows D p o c - (allRows D p o c)⁻¹)) := by
  let k := allRows D p o c
  change bathRows D p c * ((D : ℚ) ^ 2 - 1) ^ o / (k ^ 2 - 1) =
    ((D : ℚ) ^ 2 - 1) ^ o / ((D : ℚ) ^ o * (k - k⁻¹))
  have hk' : k ≠ 0 := by change 2 < k at hk; linarith
  have hk0 : 0 < k := by change 2 < k at hk; linarith
  have hs : 0 < k ^ 2 - 1 := by change 2 < k at hk; nlinarith
  have hinv : 0 < k - k⁻¹ := by
    apply sub_pos.mpr
    rw [inv_eq_one_div, div_lt_iff₀ hk0]
    nlinarith
  have hD : 0 < (D : ℚ) ^ o := by
    by_contra! h
    have ha : 0 ≤ bathRows D p c := by unfold bathRows; positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha h)) hk0
  rw [div_eq_div_iff hs.ne' (mul_pos hD hinv).ne']
  calc
    _ = (bathRows D p c * (D : ℚ) ^ o) * (((D : ℚ) ^ 2 - 1) ^ o * (k - k⁻¹)) := by ring
    _ = _ := by rw [show bathRows D p c * (D : ℚ) ^ o = k from rfl]; field_simp

/-- Increasing the physical dimension or tracing additional legs increases the bath dimensions. -/
theorem charges_decrease {D p q o c c' : ℕ} (hD : 2 ≤ D) (hp : 2 ≤ p) (hpq : p ≤ q)
    (ho : 0 < o) (hc : c ≤ c') :
    haar D q o c' ≤ haar D p o c ∧ matrixCharge D q o c' ≤ matrixCharge D p o c ∧
      scalarCharge D q o c' ≤ scalarCharge D p o c := by
  have hDq : (2 : ℚ) ≤ D := by exact_mod_cast hD
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have ha : bathRows D p c ≤ bathRows D q c' := by
    unfold bathRows
    gcongr; linarith
  have ha0 : 0 < bathRows D p c :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < p by omega)) (bathRows_ge_physical hD c)
  have hk := allRows_gt_two hD hp ho c
  have hkq := allRows_gt_two hD (hp.trans hpq) ho c'
  have hrows : allRows D p o c ≤ allRows D q o c' := mul_le_mul_of_nonneg_right ha (by positivity)
  have hInv := LargeBondFrontier.inverseSecond_le hk hrows
  have hkp0 : (0 : ℚ) < allRows D p o c := by linarith
  have hkq0 : (0 : ℚ) < allRows D q o c' := by linarith
  have hhaar : haar D q o c' ≤ haar D p o c := by
    rw [haar_rewrite hkq, haar_rewrite hk]
    have hki := (inv_le_inv₀ hkq0 hkp0).mpr hrows
    refine div_le_div_of_nonneg_left ?_ ?_
      (mul_le_mul_of_nonneg_left (sub_le_sub hrows hki) (by positivity))
    · exact pow_nonneg (by nlinarith) _
    · refine mul_pos (by positivity) (sub_pos.mpr ?_)
      rw [inv_eq_one_div, div_lt_iff₀ hkp0]
      nlinarith
  have hInv_q : 0 ≤ FrontierFive.inverseSecond (allRows D q o c') := by
    unfold FrontierFive.inverseSecond
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hhaar_q : 0 ≤ haar D q o c' := by
    unfold haar
    exact div_nonneg (mul_nonneg (ha0.trans_le ha).le (pow_nonneg (by nlinarith) _)) (by nlinarith)
  have hInv_p := hInv_q.trans hInv
  have hhaar_p := hhaar_q.trans hhaar
  have hratio : (0 : ℚ) ≤ 1 - 1 / (D : ℚ) ^ 2 := by
    have hDsq : (1 : ℚ) ≤ (D : ℚ) ^ 2 := by nlinarith
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0 < (D : ℚ) ^ 2), one_mul]
    exact hDsq
  refine ⟨hhaar, ?_, ?_⟩
  · unfold matrixCharge
    gcongr
  · dsimp only [scalarCharge]
    have hnum : 2 / allRows D q o c' ≤ 2 / allRows D p o c :=
      div_le_div_of_nonneg_left (by norm_num) hkp0 hrows
    gcongr

theorem haar_nonneg {D p o : ℕ} (hD : 2 ≤ D) (hp : 2 ≤ p) (ho : 0 < o) (c : ℕ) :
    0 ≤ haar D p o c := by
  have hDq : (2 : ℚ) ≤ D := by exact_mod_cast hD
  have hk := allRows_gt_two hD hp ho c
  unfold haar
  exact div_nonneg (mul_nonneg (by unfold bathRows; positivity) (pow_nonneg (by nlinarith) _))
    (by nlinarith)

end PEPSProofs.UniformFrontier

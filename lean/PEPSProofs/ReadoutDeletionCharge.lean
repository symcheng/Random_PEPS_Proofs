import PEPSProofs.ReadoutDeletionOrder

/-! Charge each actual denominator step by its number of closed virtual
legs, retaining the physical two-row improvement for traced steps. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem inverseFourth_factor_pos {d k : ℝ} (hd : 4 < d) (hk : k ≤ 4) :
    0 < 1 - k / d := by
  have hd0 : 0 < d := by linarith
  have h := (div_lt_one hd0).mpr (hk.trans_lt hd)
  linarith

theorem inverseFourth_weakly_decreasing {a b : ℝ} (ha : 4 < a) (hab : a ≤ b) :
    inverseFourth b ≤ inverseFourth a := by
  have hb := ha.trans_le hab
  have h (k : ℝ) (hk : 0 ≤ k) (hk4 : k ≤ 4) :
      (1 - k / b)⁻¹ ≤ (1 - k / a)⁻¹ := by
    apply (inv_le_inv₀ (inverseFourth_factor_pos hb hk4) (inverseFourth_factor_pos ha hk4)).mpr
    have hab0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hh : k / b ≤ k / a :=
      div_le_div_of_nonneg_left hk hab0 hab
    linarith
  have ha0 (k : ℝ) (hk : k ≤ 4) : 0 ≤ (1 - k / a)⁻¹ :=
    inv_nonneg.mpr (inverseFourth_factor_pos ha hk).le
  have hb0 (k : ℝ) (hk : k ≤ 4) : 0 ≤ (1 - k / b)⁻¹ :=
    inv_nonneg.mpr (inverseFourth_factor_pos hb hk).le
  unfold inverseFourth
  exact mul_le_mul (mul_le_mul (mul_le_mul
      (h 1 (by norm_num) (by norm_num)) (h 2 (by norm_num) (by norm_num)) (hb0 2 (by norm_num)) (ha0 1 (by norm_num)))
    (h 3 (by norm_num) (by norm_num)) (hb0 3 (by norm_num))
    (mul_nonneg (ha0 1 (by norm_num)) (ha0 2 (by norm_num))))
    (h 4 (by norm_num) (by norm_num)) (hb0 4 (by norm_num))
    (mul_nonneg (mul_nonneg (ha0 1 (by norm_num)) (ha0 2 (by norm_num))) (ha0 3 (by norm_num)))

theorem inverseFourth_one_le {a : ℝ} (ha : 4 < a) : 1 ≤ inverseFourth a := by
  have h (k : ℝ) (hk : 0 ≤ k) (hk4 : k ≤ 4) : 1 ≤ (1 - k / a)⁻¹ := by
    have ha0 : 0 < a := by linarith
    have hh : 0 ≤ k / a := div_nonneg hk ha0.le
    have hle := (inv_le_inv₀ zero_lt_one (inverseFourth_factor_pos ha hk4)).mpr (by linarith)
    simpa only [inv_one] using hle
  unfold inverseFourth
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (h 1 (by norm_num) (by norm_num)) (h 2 (by norm_num) (by norm_num)))
      (h 3 (by norm_num) (by norm_num))) (h 4 (by norm_num) (by norm_num))

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

open TNLean.PEPS (IncidentEdge)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem deletionCavityCost_le_rows (h : V → Option (Fin 2)) (v : V) (S : Finset (IncidentEdge G v))
    (r : ℕ) (hr : r = 1 ∨ (r = 2 ∧ h v = none))
    (hd : 4 < D ^ S.card) :
    deletionCavityCost h v S D ≤ ENNReal.ofReal (inverseFourth ((r * D ^ S.card : ℕ) : ℝ)) := by
  unfold deletionCavityCost
  rcases hr with rfl | ⟨rfl, hr⟩
  · by_cases hv : h v = none
    · simp only [hv, ite_true, one_mul]
      apply ENNReal.ofReal_le_ofReal
      apply inverseFourth_weakly_decreasing (by exact_mod_cast hd)
      exact_mod_cast (show D ^ S.card ≤ 2 * D ^ S.card by omega)
    · simp [hv]
  · simp [hr]

omit [Fintype V] in
/-- A mixed order uses one physical row in the bound. A fully traced
order uses two. The base double-closed charge is paid at most once per
step, and the single-closed charge only at one-predecessor steps. -/
theorem nativeDeletionPlan_charge {U T : Finset V} (plan : NativeDeletionPlan G D U T)
    (hD : 5 ≤ D) (h : V → Option (Fin 2)) (r : ℕ)
    (hr : r = 1 ∨ (r = 2 ∧ ∀ v, h v = none)) :
    plan.cost h ≤
      (ENNReal.ofReal (inverseFourth ((r * D ^ 2 : ℕ) : ℝ))) ^ plan.siteCount *
      (ENNReal.ofReal (inverseFourth ((r * D : ℕ) : ℝ))) ^ plan.oneLegCount := by
  let A := ENNReal.ofReal (inverseFourth ((r * D ^ 2 : ℕ) : ℝ))
  let B := ENNReal.ofReal (inverseFourth ((r * D : ℕ) : ℝ))
  have hr0 : 1 ≤ r := by omega
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hA : 1 ≤ A := by
    change 1 ≤ ENNReal.ofReal (inverseFourth ((r * D ^ 2 : ℕ) : ℝ))
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (inverseFourth_one_le _)
    exact_mod_cast (show 4 < r * D ^ 2 from (by omega : 4 < D ^ 2).trans_le (Nat.le_mul_of_pos_left _ (by omega)))
  induction plan with
  | stop U =>
      simp [NativeDeletionPlan.cost, NativeDeletionPlan.siteCount, NativeDeletionPlan.oneLegCount]
  | @step U T v hv S hd hS tail ih =>
      let e := if S.card = 1 then 1 else 0
      have hcost0 := deletionCavityCost_le_rows h v S r (hr.imp id (fun h ↦ ⟨h.1, h.2 v⟩)) hd
      have hcost : deletionCavityCost h v S D ≤ A * B ^ e := by
        by_cases h1 : S.card = 1
        · have hb : deletionCavityCost h v S D ≤ B := by simpa only [B, h1, pow_one] using hcost0
          simpa only [e, h1, ite_true, pow_one] using hb.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hA (show 0 ≤ B from zero_le)))
        · have hm : 2 ≤ S.card := by
            by_contra! hx
            have h0 : S.card = 0 := by omega
            simp [h0] at hd
          have hmono : D ^ 2 ≤ D ^ S.card := Nat.pow_le_pow_right (by omega) hm
          have hA' : ENNReal.ofReal (inverseFourth ((r * D ^ S.card : ℕ) : ℝ)) ≤ A := by
            apply ENNReal.ofReal_le_ofReal
            exact inverseFourth_weakly_decreasing
              (by exact_mod_cast (show 4 < r * D ^ 2 from
                (by omega : 4 < D ^ 2).trans_le (Nat.le_mul_of_pos_left _ (by omega))))
              (by exact_mod_cast Nat.mul_le_mul_left r hmono)
          simpa only [e, h1, ite_false, pow_zero, mul_one] using hcost0.trans hA'
      change deletionCavityCost h v S D * tail.cost h ≤
        A ^ (1 + tail.siteCount) * B ^ (e + tail.oneLegCount)
      calc
        _ ≤ (A * B ^ e) * tail.cost h := mul_le_mul_of_nonneg_right hcost zero_le
        _ ≤ (A * B ^ e) * (A ^ tail.siteCount * B ^ tail.oneLegCount) := mul_le_mul_of_nonneg_left ih zero_le
        _ = _ := by simp only [pow_add, pow_one]; ac_rfl

end PEPSProofs.ReadoutBorn

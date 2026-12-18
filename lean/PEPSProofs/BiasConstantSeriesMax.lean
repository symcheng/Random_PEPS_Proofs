import PEPSProofs.BiasConstantSeriesBounds

/-! A uniform upper bound for the series in `bias:lem:meaninverse` at
q = 3/2. We differentiate polynomials times the prefactor. Pairing
adjacent coefficients makes the sign test decreasing in x. This avoids
interchanging the infinite sum and a derivative. -/

noncomputable section

namespace PEPSProofs.BiasConstant

namespace Series

private def scale (x : ℝ) : ℝ :=
  Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) * Real.exp (-x) / x

private theorem term_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.sqrt Real.pi * t ^ (3 / 2 : ℝ) * Real.exp (-t) *
      (coeff n * t ^ n)) (scale x * (coeff n * x ^ n * (3 / 2 + n - x))) x := by
  have hp := Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hx.ne')
  have he := (hasDerivAt_id' x).neg.exp
  have ht := (hasDerivAt_pow n x).const_mul (coeff n)
  convert ((hp.const_mul (Real.sqrt Real.pi)).mul he).mul ht using 1
  simp only [scale, Real.rpow_sub_one hx.ne', Pi.neg_apply, Pi.mul_apply]
  cases n with
  | zero => simp; field_simp; ring
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

private theorem value_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (value n) (scale x * slope n x) x := by
  induction n with
  | zero =>
    unfold value
    simpa [poly, slope, loss, coeff] using term_deriv 0 hx
  | succ n ih =>
    rw [slope_succ, mul_add, ← Nat.cast_add_one]
    convert ih.add (term_deriv (n + 1) hx) using 1
    funext t
    simp only [value, poly, Pi.add_apply, Finset.sum_range_succ, mul_add]

private theorem slope_anti (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    slope n y ≤ slope n x := by
  unfold slope loss
  have h := coeff_nonneg n
  gcongr with i
  have hi := coeff_nonneg i
  positivity

private theorem slope_nonneg {n : ℕ} (hn : 13 ≤ n) {x : ℝ} (hx : 0 < x)
    (hl : x ≤ 2.9043) : 0 ≤ slope n x := by
  refine le_trans ?_ (slope_anti n hx.le hl)
  induction n, hn using Nat.le_induction with
  | base => exact slope_left
  | succ n hn ih =>
    rw [slope_succ]
    have h : (13 : ℝ) ≤ n := by exact_mod_cast hn
    have hc := coeff_nonneg (n + 1)
    exact add_nonneg ih (mul_nonneg (by positivity) (by linarith))

private theorem slope_nonpos {n : ℕ} (hn : 13 ≤ n) {x : ℝ}
    (hu : 2.9044 ≤ x) : slope n x ≤ 0 := by
  refine (slope_anti n (by norm_num) hu).trans ?_
  have hloss : loss 9 2.9044 ≤ loss n 2.9044 := by
    unfold loss
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
    intro i _ _
    have hi := coeff_nonneg i
    positivity
  have h := coeff_nonneg n
  exact sub_nonpos.mpr ((sub_nonpos.mpr (loss_right.trans hloss)).trans (by positivity))

/-- Outside the bracket, the derivative points toward it. -/
theorem value_le {n : ℕ} (hn : 13 ≤ n) {x : ℝ} (hx : 0 < x) : value n x ≤ 1.368 := by
  have hs (y : ℝ) (hy : 0 < y) : 0 ≤ scale y := by
    unfold scale
    positivity
  have hlu : (2.9043 : ℝ) ≤ 2.9044 := by norm_num
  rcases le_total x 2.9043 with hl | hl
  · have hm : MonotoneOn (value n) (Set.Ioc 0 2.9043) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
        (f' := fun y ↦ scale y * slope n y)
        (fun y hy ↦ (value_deriv n hy.1).continuousAt.continuousWithinAt)
        (fun y hy ↦ (value_deriv n (interior_subset hy).1).hasDerivWithinAt) ?_
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := interior_subset hy
      exact mul_nonneg (hs y hy₁) (slope_nonneg hn hy₁ hy₂)
    exact (hm ⟨hx, hl⟩ ⟨hx.trans_le hl, le_rfl⟩ hl).trans (value_bracket hn le_rfl hlu)
  rcases le_total x 2.9044 with hu | hu
  · exact value_bracket hn hl hu
  have hpos : (0 : ℝ) < 2.9044 := by norm_num
  have hm : AntitoneOn (value n) (Set.Ici 2.9044) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (f' := fun y ↦ scale y * slope n y)
      (fun y hy ↦ (value_deriv n (hpos.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (value_deriv n (hpos.trans_le (interior_subset hy))).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 2.9044 ≤ y := interior_subset hy
    exact mul_nonpos_of_nonneg_of_nonpos (hs y (hpos.trans_le hy')) (slope_nonpos hn hy')
  exact (hm Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu).trans (value_bracket hn hlu le_rfl)

end Series

/-- Every finite partial sum in the scalar inverse moment at q = 3/2
satisfies the same bound, including those cut off before degree 13. -/
theorem series_max {x : ℝ} (hx : 0 < x) (N : ℕ) :
    Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) * Real.exp (-x) *
      (∑ n ∈ Finset.range N, coeff n * x ^ n) ≤ 1.368 := by
  refine le_trans ?_ (Series.value_le (n := N + 13) (by omega) hx)
  unfold Series.value Series.poly
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun i _ _ ↦ mul_nonneg (coeff_nonneg i) (pow_nonneg hx.le i)

end PEPSProofs.BiasConstant

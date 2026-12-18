import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-! Growth of the number of good tubes requested in the random-minor
argument of `thm:signedlocalproducts` (SM, `app:signedlocalproducts`). -/

namespace PEPSProofs.SignedLocalProduct

open Filter Asymptotics

/-- The unrounded logarithm of the target number of tubes, with n = 2r + 6. -/
noncomputable def tubeExponent (C : ℝ) (r N : ℕ) : ℝ :=
  Real.log N / (16 * C * (2 * (r : ℝ) + 6))

/-- The paper's choice ⌊N^(1/(16 C n))⌋ for N ≥ 1. -/
noncomputable def tubeCount (C : ℝ) (r N : ℕ) : ℕ :=
  ⌊Real.exp (tubeExponent C r N)⌋₊

/-- After clearing the denominator, the cost of a square minor of order
K + 1 is at most 384 C times K²(r + 1). -/
theorem minor_isLittleO_tubeExponent (K r N : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hK : ∀ᶠ i in atTop, 1 ≤ K i)
    (hsmall : (fun i ↦ (K i : ℝ) ^ 2 * ((r i : ℝ) + 1)) =o[atTop]
      (fun i ↦ Real.log (N i))) :
    (fun i ↦ ((K i + 1 : ℕ) : ℝ) ^ 2) =o[atTop] (fun i ↦ tubeExponent C (r i) (N i)) := by
  have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  unfold tubeExponent
  rw [← isLittleO_mul_iff_isLittleO_div (Eventually.of_forall (fun i ↦
    show 16 * C * (2 * (r i : ℝ) + 6) ≠ 0 by positivity))]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (384 * C) ?_) hsmall
  filter_upwards [hK] with i hi
  have hi' : (1 : ℝ) ≤ K i := by exact_mod_cast hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  calc
    _ ≤ 16 * C * (6 * ((r i : ℝ) + 1)) * (2 * (K i : ℝ)) ^ 2 := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) (r i)]
    _ = _ := by ring

/-- The integer target is positive even before taking limits. -/
theorem one_le_tubeCount {C : ℝ} (hC : 1 ≤ C) (r N : ℕ) : 1 ≤ tubeCount C r N := by
  unfold tubeCount
  rw [Nat.one_le_floor_iff, Real.one_le_exp_iff]
  have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)

/-- Since the square minor size is at least one, the exponent tends to
infinity. Taking a floor therefore leaves the log asymptotic unchanged. -/
theorem log_tubeCount_equiv (K r N : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hminor : (fun i ↦ ((K i + 1 : ℕ) : ℝ) ^ 2) =o[atTop]
      (fun i ↦ tubeExponent C (r i) (N i))) :
    (fun i ↦ Real.log (tubeCount C (r i) (N i))) ~[atTop]
      (fun i ↦ tubeExponent C (r i) (N i)) := by
  have hone : (fun _ ↦ (1 : ℝ)) =o[atTop] (fun i ↦ tubeExponent C (r i) (N i)) := by
    refine IsBigO.trans_isLittleO (isBigO_of_le _ ?_) hminor
    intro i
    rw [norm_one, Real.norm_of_nonneg (sq_nonneg _)]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos (K i))
  have hdiv : Tendsto (fun i ↦ tubeExponent C (r i) (N i)) atTop atTop := by
    refine ((isLittleO_one_left_iff ℝ).mp hone).congr (fun i ↦ ?_)
    have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
    exact Real.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
  have hexp := Real.tendsto_exp_atTop.comp hdiv
  simpa only [Function.comp_apply, Real.log_exp, tubeCount] using
    (isEquivalent_nat_floor.comp_tendsto hexp).log hexp

/-- The two tube-count hypotheses needed by `tendsto_zero_of_minor_bound`
follow from the K²(r + 1) hypothesis in `thm:signedlocalproducts`. -/
theorem tubeCount_growth (K r N : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hK : ∀ᶠ i in atTop, 1 ≤ K i)
    (hsmall : (fun i ↦ (K i : ℝ) ^ 2 * ((r i : ℝ) + 1)) =o[atTop]
      (fun i ↦ Real.log (N i))) :
    (∀ᶠ i in atTop, 1 ≤ tubeCount C (r i) (N i)) ∧
      (fun i ↦ ((K i + 1 : ℕ) : ℝ) ^ 2) =o[atTop]
        (fun i ↦ Real.log (tubeCount C (r i) (N i))) := by
  have hminor := minor_isLittleO_tubeExponent K r N hC hK hsmall
  exact ⟨Eventually.of_forall fun i ↦ one_le_tubeCount hC (r i) (N i),
    hminor.trans_isBigO (log_tubeCount_equiv K r N hC hminor).isBigO_symm⟩

/-- With n = 2r + 6, the radius hypothesis absorbs the cost n log(2(n + 1))
in the lower bound for the probability that a candidate tube is good. -/
theorem tubeLength_log_isLittleO (r N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hr : (fun i ↦ (r i : ℝ)) =o[atTop]
      (fun i ↦ Real.log (N i) / Real.log (Real.log (N i)))) :
    (fun i ↦ (2 * (r i : ℝ) + 6) * Real.log (2 * ((2 * (r i : ℝ) + 6) + 1))) =o[atTop]
      (fun i ↦ Real.log (N i)) := by
  let n := fun i ↦ 2 * (r i : ℝ) + 6
  have hlog : Tendsto (fun i ↦ Real.log (N i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hloglog : Tendsto (fun i ↦ Real.log (Real.log (N i))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hscale := (isLittleO_mul_iff_isLittleO_div (hloglog.eventually_ne_atTop 0)).mpr hr
  have hcost : (fun i ↦ Real.log (Real.log (N i)) * (2 * (n i + 1))) =o[atTop]
      (fun i ↦ Real.log (N i)) := by
    refine ((hscale.const_mul_left 4).add
      ((Real.isLittleO_log_id_atTop.comp_tendsto hlog).const_mul_left 14)).congr_left ?_
    intro i
    simp only [Function.comp_apply, n]
    ring
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) hcost
  filter_upwards [hloglog.eventually_ge_atTop 1, hcost.eventuallyLE] with i hi hb
  have hsize : 1 ≤ 2 * (n i + 1) := by unfold n; linarith [Nat.cast_nonneg (α := ℝ) (r i)]
  have hn₀ : 0 ≤ n i := by unfold n; positivity
  have hll : 0 ≤ Real.log (Real.log (N i)) := zero_le_one.trans hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at hb
  have hle : 2 * (n i + 1) ≤ Real.log (N i) :=
    (le_mul_of_one_le_left (by positivity) hi).trans hb
  change ‖n i * Real.log (2 * (n i + 1))‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hn₀ (Real.log_nonneg hsize)),
    Real.norm_of_nonneg (by positivity), mul_comm (n i)]
  exact mul_le_mul (Real.log_le_log (by positivity) hle) (by linarith) hn₀ hll

/-- At the chosen t, the paper's exponential lower bound on one candidate's
success probability is eventually at least N^(-1/8). -/
theorem tube_probability_lower (r N : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hN : Tendsto N atTop atTop)
    (hr : (fun i ↦ (r i : ℝ)) =o[atTop]
      (fun i ↦ Real.log (N i) / Real.log (Real.log (N i)))) :
    ∀ᶠ i in atTop, (N i : ℝ) ^ (-1 / 8 : ℝ) ≤
      Real.exp (-(C * (2 * (r i : ℝ) + 6)) *
        Real.log (((2 * (r i : ℝ) + 6) + 1) * ((tubeCount C (r i) (N i) : ℝ) + 1))) := by
  have hcost := (tubeLength_log_isLittleO r N hN hr).const_mul_left C
  filter_upwards [hN.eventually_gt_atTop 0,
    hcost.def (show 0 < (1 : ℝ) / 16 by norm_num)] with i hpos hb
  let n := 2 * (r i : ℝ) + 6
  let t := tubeCount C (r i) (N i)
  let x := tubeExponent C (r i) (N i)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hn : 0 < n := by unfold n; positivity
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast one_le_tubeCount hC (r i) (N i)
  have hfloor : (t : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos _).le
  have hlog : Real.log ((n + 1) * ((t : ℝ) + 1)) ≤ Real.log (2 * (n + 1)) + x := by
    have hle : (t : ℝ) + 1 ≤ 2 * Real.exp x := by linarith
    calc
      _ ≤ Real.log (2 * (n + 1) * Real.exp x) := by
        rw [mul_assoc, mul_left_comm 2]
        exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity))
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hx : C * n * x = Real.log (N i) / 16 := by
    change C * n * (Real.log (N i) / (16 * C * n)) = _
    field_simp
  change ‖C * (n * Real.log (2 * (n + 1)))‖ ≤ _ at hb
  rw [Real.norm_of_nonneg (mul_nonneg hC₀.le (mul_nonneg hn.le (Real.log_nonneg (by linarith)))),
    Real.norm_of_nonneg (Real.log_natCast_nonneg _), ← mul_assoc] at hb
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  change Real.log (N i) * _ ≤ -(C * n) * Real.log ((n + 1) * ((t : ℝ) + 1))
  linarith only [hb, hx, mul_le_mul_of_nonneg_left hlog (mul_pos hC₀ hn).le]

/-- One candidate per disjoint square of side 2n, as in `app:separatortubes`.
Natural division implements the floor before squaring. -/
def tubePacking (r L : ℕ) : ℕ := (L / (2 * (2 * r + 6))) ^ 2

/-- In terms of x = log N / 8, the radius cost guarantees 4n ≤ exp x.
This suffices for at least exp(3x) disjoint squares along either axis. -/
theorem tubePacking_axis_lower {r L : ℕ} (hL : 0 < L)
    (hcost : (2 * (r : ℝ) + 6) * Real.log (2 * ((2 * (r : ℝ) + 6) + 1)) ≤
      Real.log (L ^ 2 : ℕ) / 8) :
    Real.exp (3 * (Real.log (L ^ 2 : ℕ) / 8)) ≤ ((L / (2 * (2 * r + 6)) : ℕ) : ℝ) := by
  let n := 2 * (r : ℝ) + 6
  let x := Real.log (L ^ 2 : ℕ) / 8
  have hn : 2 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hn₀ : 0 < n := by linarith
  have hx : 0 ≤ x := div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
  have hsize : 2 * n * 2 ≤ Real.exp x := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    calc
      _ ≤ Real.log ((2 * (n + 1)) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (2 * (n + 1)) := by rw [Real.log_pow]; norm_num
      _ ≤ n * Real.log (2 * (n + 1)) :=
        mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by linarith))
      _ ≤ x := hcost
  have hhalf : Real.exp (3 * x) ≤ L / (2 * n) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ Real.exp (3 * x) * Real.exp x := mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
      _ = L := by
        rw [← Real.exp_add]
        have he : 3 * x + x = Real.log L := by
          unfold x
          rw [Nat.cast_pow, Real.log_pow]
          push_cast
          ring
        rw [he, Real.exp_log (by positivity)]
  have haxis : 1 ≤ L / (2 * n) := by
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 3 * x by positivity)]
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  exact hhalf.trans (Nat.div_two_lt_floor haxis).le

/-- The requested number of tubes is bounded above by N^(1/8). -/
theorem tubeCount_le_exp {C : ℝ} (hC : 1 ≤ C) (r N : ℕ) :
    (tubeCount C r N : ℝ) ≤ Real.exp (Real.log N / 8) := by
  have hden : 8 ≤ 16 * C * (2 * (r : ℝ) + 6) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  refine (Nat.floor_le (Real.exp_pos (tubeExponent C r N)).le).trans ?_
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left
    (Real.log_natCast_nonneg N) (by norm_num) hden)

/-- The separated packing gives M p ≥ N^(5/8) with p = N^(-1/8).
This counts full squares only, including when their side does not divide L. -/
theorem tubePacking_mean_lower (r L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hr : (fun i ↦ (r i : ℝ)) =o[atTop]
      (fun i ↦ Real.log (L i ^ 2 : ℕ) / Real.log (Real.log (L i ^ 2 : ℕ)))) :
    ∀ᶠ i in atTop, Real.exp (5 * (Real.log (L i ^ 2 : ℕ) / 8)) ≤
      (tubePacking (r i) (L i) : ℝ) * ((L i ^ 2 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  have hcost := tubeLength_log_isLittleO r (fun i ↦ L i ^ 2)
    (hL.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)) hr
  filter_upwards [hL.eventually_gt_atTop 0,
    hcost.def (show 0 < (1 : ℝ) / 8 by norm_num)] with i hi hb
  have haxis := tubePacking_axis_lower (r := r i) hi (by
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at hb
    exact (Real.le_norm_self _).trans (hb.trans_eq (by ring)))
  let x := Real.log (L i ^ 2 : ℕ) / 8
  rw [Real.rpow_def_of_pos (by positivity), tubePacking, Nat.cast_pow (L i / (2 * (2 * r i + 6)))]
  calc
    _ = Real.exp (3 * x) ^ 2 * Real.exp (Real.log (L i ^ 2 : ℕ) * (-1 / 8)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold x
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le haxis 2) (Real.exp_pos _).le

/-- The mean lower bound M p diverges and the threshold t is eventually
below half of it, as required by `goodTubeCount_lower_tail`. -/
theorem tubePacking_growth (r L : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hr : (fun i ↦ (r i : ℝ)) =o[atTop]
      (fun i ↦ Real.log (L i ^ 2 : ℕ) / Real.log (Real.log (L i ^ 2 : ℕ)))) :
    Tendsto (fun i ↦ (tubePacking (r i) (L i) : ℝ) *
      ((L i ^ 2 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) atTop atTop ∧
    ∀ᶠ i in atTop, (tubeCount C (r i) (L i ^ 2) : ℝ) ≤
      (tubePacking (r i) (L i) : ℝ) * ((L i ^ 2 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) / 2 := by
  let x := fun i ↦ Real.log (L i ^ 2 : ℕ) / 8
  have hx : Tendsto x atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (hL.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)))).atTop_div_const (by norm_num)
  have hbound := tubePacking_mean_lower r L hL hr
  refine ⟨tendsto_atTop_mono' _ hbound
    (Real.tendsto_exp_atTop.comp (hx.const_mul_atTop (by norm_num : (0 : ℝ) < 5))), ?_⟩
  have h4 := Real.tendsto_exp_atTop.comp (hx.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hbound, h4.eventually_ge_atTop 2] with i hmp htwo
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ hmp
  change _ ≤ Real.exp (5 * x i)
  rw [show 5 * x i = x i + 4 * x i by ring, Real.exp_add]
  exact mul_le_mul (tubeCount_le_exp hC _ _) htwo (by norm_num) (Real.exp_pos _).le

end PEPSProofs.SignedLocalProduct

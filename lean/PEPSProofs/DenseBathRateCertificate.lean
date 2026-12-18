import PEPSProofs.ReadoutContourCountPolygons
import Mathlib.Data.Nat.Log

/-! The explicit contraction threshold in the dense measurement-profile proof.
The spin and moment factors are the manuscript's (K), (B), (P), and (C). -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The full four-replica row sum with (d) virtual dimensions. -/
def denseBathSpin (d : ℝ) : ℝ :=
  ∏ j ∈ Finset.range 3, (1 + (j + 1 : ℕ) / d)

/-- The negative eighth moment of a mean-one Gamma variable of shape (d). -/
def denseBathInverseEighth (d : ℝ) : ℝ :=
  ∏ j ∈ Finset.range 8, (1 - (j + 1 : ℕ) / d)⁻¹

/-- The positive eighth moment of a mean-one Gamma variable of shape (d). -/
def denseBathPositiveEighth (d : ℝ) : ℝ :=
  ∏ j ∈ Finset.range 8, (1 + (j : ℝ) / d)

/-- The bound on all three deletion factors after the outer Hölder power. -/
def denseBathCavity (d s : ℝ) : ℝ :=
  denseBathInverseEighth d ^ (s / 4) *
    (denseBathPositiveEighth d * denseBathInverseEighth (2 * d)) ^ (1 / 8 : ℝ)

private theorem denseBathSpin_pos {d : ℝ} (hd : 0 < d) : 0 < denseBathSpin d := by
  unfold denseBathSpin
  exact Finset.prod_pos fun j _ ↦ by positivity

private theorem denseBathPositiveEighth_pos {d : ℝ} (hd : 0 < d) :
    0 < denseBathPositiveEighth d := by
  unfold denseBathPositiveEighth
  exact Finset.prod_pos fun j _ ↦ by positivity

private theorem denseBathInverseFactor_pos {d : ℝ} (hd : 8 < d) {j : ℕ}
    (hj : j ∈ Finset.range 8) : 0 < (1 - (j + 1 : ℕ) / d)⁻¹ := by
  have hd0 : 0 < d := by linarith
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one hd0).mpr (hj'.trans_lt hd)))

private theorem denseBathInverseEighth_pos {d : ℝ} (hd : 8 < d) :
    0 < denseBathInverseEighth d := by
  unfold denseBathInverseEighth
  exact Finset.prod_pos fun _ hj ↦ denseBathInverseFactor_pos hd hj

private theorem denseBathCavity_pos {d s : ℝ} (hd : 8 < d) : 0 < denseBathCavity d s :=
  mul_pos (Real.rpow_pos_of_pos (denseBathInverseEighth_pos hd) _)
    (Real.rpow_pos_of_pos (mul_pos (denseBathPositiveEighth_pos (by linarith))
      (denseBathInverseEighth_pos (by linarith))) _)

theorem denseBath_log_spin_le {d : ℝ} (hd : 0 < d) : Real.log (denseBathSpin d) ≤ 6 / d := by
  rw [denseBathSpin, Real.log_prod (fun j _ ↦ by positivity)]
  calc
    _ ≤ ∑ j ∈ Finset.range 3, (j + 1 : ℕ) / d := Finset.sum_le_sum fun j _ ↦ by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (j + 1 : ℕ) / d)]
    _ = _ := by norm_num [Finset.sum_range_succ]; ring

private theorem denseBath_log_positiveEighth_le {d : ℝ} (hd : 0 < d) :
    Real.log (denseBathPositiveEighth d) ≤ 28 / d := by
  rw [denseBathPositiveEighth, Real.log_prod (fun j _ ↦ by positivity)]
  calc
    _ ≤ ∑ j ∈ Finset.range 8, (j : ℝ) / d := Finset.sum_le_sum fun j _ ↦ by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (j : ℝ) / d)]
    _ = _ := by norm_num [Finset.sum_range_succ]; ring

private theorem denseBath_log_inverseFactor_le {d x : ℝ} (hd : 8 < d) (hx0 : 0 ≤ x) (hx : x ≤ 8) :
    Real.log (1 - x / d)⁻¹ ≤ x / (d - 8) := by
  have hd0 : 0 < d := by linarith
  have hd8 : 0 < d - 8 := by linarith
  have hdx : 0 < d - x := by linarith
  have hInv : (1 - x / d)⁻¹ = d / (d - x) := by field_simp
  calc
    _ ≤ (1 - x / d)⁻¹ - 1 := Real.log_le_sub_one_of_pos (hInv ▸ div_pos hd0 hdx)
    _ = x / (d - x) := by rw [hInv]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left hx0 hd8 (by linarith)

private theorem denseBath_log_inverseEighth_le {d : ℝ} (hd : 8 < d) :
    Real.log (denseBathInverseEighth d) ≤ 36 / (d - 8) := by
  rw [denseBathInverseEighth, Real.log_prod (fun _ hj ↦ (denseBathInverseFactor_pos hd hj).ne')]
  calc
    _ ≤ ∑ j ∈ Finset.range 8, (j + 1 : ℕ) / (d - 8) := Finset.sum_le_sum fun j hj ↦
      denseBath_log_inverseFactor_le hd (by positivity) (by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    _ = _ := by norm_num [Finset.sum_range_succ]; ring

private theorem denseBath_log_cavity_le {d s : ℝ} (hd : 8 < d) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    Real.log (denseBathCavity d s) ≤ 9 / (d - 8) + (7 / 2) / d + (9 / 2) / (2 * d - 8) := by
  have hDPos := denseBathInverseEighth_pos hd
  have hPPos := denseBathPositiveEighth_pos (d := d) (by linarith)
  have hFPos := denseBathInverseEighth_pos (d := 2 * d) (by linarith)
  rw [denseBathCavity, Real.log_mul (Real.rpow_pos_of_pos hDPos _).ne'
    (Real.rpow_pos_of_pos (mul_pos hPPos hFPos) _).ne',
    Real.log_rpow hDPos, Real.log_rpow (mul_pos hPPos hFPos), Real.log_mul hPPos.ne' hFPos.ne']
  have hFirst := mul_le_mul_of_nonneg_left (denseBath_log_inverseEighth_le hd)
    (show 0 ≤ s / 4 by positivity)
  have hSigned := mul_le_mul_of_nonneg_right
    (show s / 4 ≤ 1 / 4 by linarith) (show 0 ≤ 36 / (d - 8) by positivity)
  have hPositive := denseBath_log_positiveEighth_le (d := d) (by linarith)
  have hFull := denseBath_log_inverseEighth_le (d := 2 * d) (by linarith)
  simp only [div_eq_mul_inv] at hFirst hSigned hPositive hFull ⊢
  linarith only [hFirst, hSigned, hPositive, hFull]

private theorem denseBath_log_cavity_le_aux {d s u c : ℝ} (hu : 8 < u) (hd : u ≤ d)
    (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (hc : 9 * u / (u - 8) + 7 / 2 + (9 / 2) * u / (2 * u - 8) ≤ c) :
    Real.log (denseBathCavity d s) ≤ c / d := by
  have hd0 : 0 < d := by linarith
  have h₁ : 9 / (d - 8) ≤ (9 * u / (u - 8)) / d := by
    rw [div_le_div_iff₀ (by linarith) hd0, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith only [hd]
  have h₂ : (9 / 2) / (2 * d - 8) ≤ ((9 / 2) * u / (2 * u - 8)) / d := by
    rw [div_le_div_iff₀ (by linarith) hd0]
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [hd]
  have hc' := div_le_div_of_nonneg_right hc hd0.le
  rw [add_div, add_div] at hc'
  exact (denseBath_log_cavity_le (hu.trans_le hd) hs0 hs).trans (by linarith)

theorem denseBath_log_cavity_le_seventeen {d s : ℝ} (hd : 64 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    Real.log (denseBathCavity d s) ≤ 17 / d :=
  denseBath_log_cavity_le_aux (u := 64) (by norm_num) hd hs0 hs (by norm_num)

theorem denseBath_log_cavity_le_fifteen {d s : ℝ} (hd : 64 ^ 2 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    Real.log (denseBathCavity d s) ≤ 15 / d :=
  denseBath_log_cavity_le_aux (u := 64 ^ 2) (by norm_num) hd hs0 hs (by norm_num)

/-- Fractional exponent and contour radius for the general (k)-box profile. -/
def denseBathFraction (D : ℕ) : ℝ := 1 - 1 / (16 * (Nat.clog 2 D : ℝ))

def denseBathRadius (d : ℝ) : ℝ := (7 / 4) / Real.sqrt d

/-- The area and boundary charges after using `torus_bath_card_lower_bound`
with density (1/k^2) and boundary allowance one. -/
def denseBathArea (d k s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-s / (2 * k ^ 2)) * denseBathSpin (d ^ 2) ^ (s / 2) * denseBathCavity (d ^ 2) s

def denseBathEdge (d s : ℝ) : ℝ :=
  (2 : ℝ) ^ (s / 2) * d ^ (-s / 2) * denseBathSpin d ^ (s / 4) *
    denseBathCavity d s ^ (1 / 2 : ℝ) * denseBathCavity (d ^ 2) s

def denseBathBase (d k s Gz : ℝ) : ℝ :=
  denseBathArea d k s * (1 + Gz) * max 1 (denseBathEdge d s / denseBathRadius d) ^ 2

theorem denseBath_fraction_spec {D : ℕ} (hD : 64 ≤ D) :
    (95 / 96 : ℝ) ≤ denseBathFraction D ∧ denseBathFraction D < 1 ∧
      (1 - denseBathFraction D) * Real.log (D : ℝ) ≤ Real.log 2 / 16 := by
  set n := Nat.clog 2 D
  have hp : D ≤ 2 ^ n := Nat.le_pow_clog (by decide) D
  have hn : 6 ≤ n := by
    by_contra! h
    have h' : 2 ^ n ≤ (2 : ℕ) ^ 5 := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at h'
    omega
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hplog := Real.log_le_log hD0 (show (D : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast hp)
  rw [Real.log_pow] at hplog
  unfold denseBathFraction
  rw [← show n = Nat.clog 2 D from rfl]
  refine ⟨?_, by linarith [div_pos one_pos (show 0 < 16 * (n : ℝ) by positivity)], ?_⟩
  · linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 16 * 6)
      (mul_le_mul_of_nonneg_left hn' (by norm_num : (0 : ℝ) ≤ 16))]
  · have h₀ : (1 : ℝ) - (1 - 1 / (16 * (n : ℝ))) = 1 / (16 * (n : ℝ)) := by ring
    rw [h₀, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    convert hplog using 1
    ring

private theorem denseBath_log_two_lower : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hsmall : (1 / 15 : ℝ) ≤ Real.log (15 / 14) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (15 / 14)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have h := Real.log_le_log (by positivity : (0 : ℝ) < (15 / 14) ^ (10 : ℕ))
    (by norm_num : ((15 / 14 : ℝ) ^ (10 : ℕ)) ≤ 2)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

private theorem denseBath_log_edge_allowance :
    (17 / 32 : ℝ) * Real.log 2 + 11 / 64 ≤ Real.log (7 / 4) := by
  have hTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (17 : ℕ))
    (by norm_num : (2 : ℝ) ^ (17 : ℕ) ≤ (35 / 24) ^ (32 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hTwo
  norm_num only [Nat.cast_ofNat] at hTwo
  have hSeventeen : (1 / 17 : ℝ) ≤ Real.log (17 / 16) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (17 / 16)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have hSix := Real.log_le_log (by norm_num : (0 : ℝ) < (17 / 16) ^ (3 : ℕ))
    (by norm_num : (17 / 16 : ℝ) ^ (3 : ℕ) ≤ 6 / 5)
  rw [Real.log_pow] at hSix
  norm_num only [Nat.cast_ofNat] at hSix
  have hAllowance : Real.log (35 / 24) + Real.log (6 / 5) = Real.log (7 / 4) := by
    rw [← Real.log_mul (by norm_num : (35 / 24 : ℝ) ≠ 0) (by norm_num : (6 / 5 : ℝ) ≠ 0)]
    norm_num
  linarith only [hTwo, hSix, hSeventeen, hAllowance]

theorem denseBath_edge_le_radius {d s : ℝ} (hd : 64 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (hsLog : (1 - s) * Real.log d ≤ Real.log 2 / 16) :
    denseBathEdge d s ≤ denseBathRadius d := by
  have hd0 : 0 < d := by linarith
  have hd2 : 64 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
  have hK := denseBathSpin_pos hd0
  have hC := denseBathCavity_pos (d := d) (s := s) (by linarith)
  have hC₂ := denseBathCavity_pos (d := d ^ 2) (s := s) (by linarith)
  have hRoot := Real.sqrt_pos.mpr hd0
  apply (le_div_iff₀ hRoot).mpr
  apply (Real.log_le_log_iff (by unfold denseBathEdge; positivity) (by norm_num)).mp
  unfold denseBathEdge
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hd0, Real.log_rpow hK,
    Real.log_rpow hC, Real.log_sqrt hd0.le]
  have hLogK := (mul_le_mul_of_nonneg_left (denseBath_log_spin_le hd0)
    (show 0 ≤ s / 4 by positivity)).trans (mul_le_mul_of_nonneg_right
      (show s / 4 ≤ 1 / 4 by linarith) (show 0 ≤ 6 / d by positivity))
  have hLogC := denseBath_log_cavity_le_seventeen hd hs0 hs
  have hLogC₂ := denseBath_log_cavity_le_fifteen hd2 hs0 hs
  have hSize : 15 / d ^ 2 ≤ ((15 / 64 : ℝ) / d) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd0) hd0]
    nlinarith only [mul_nonneg hd0.le (sub_nonneg.mpr hd)]
  have hLimit : (11 : ℝ) / d ≤ 11 / 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hAreaLog := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ Real.log 2 by exact Real.log_nonneg (by norm_num))
  have hEq : -s / 2 * Real.log d + Real.log d / 2 = (1 - s) * Real.log d / 2 := by ring
  simp only [div_eq_mul_inv] at hLogK hLogC hLogC₂ hSize hLimit hsLog hEq ⊢
  linarith only [hLogK, hLogC, hLogC₂, hSize, hAreaLog, hsLog, hEq, hLimit,
    denseBath_log_edge_allowance, show 0 ≤ d⁻¹ by positivity]

/-- The logarithm of the complete contour base at the manuscript threshold.
The remaining input to this comparison is the upper bound on the polygon sum. -/
theorem denseBath_log_base_le_of_polygon {D k : ℕ} (hk : 0 < k) (hD : 64 ≤ D)
    (hDk : 11 * k ≤ D) {Gz : ℝ} (hG₀ : 0 ≤ Gz)
    (hG : Gz ≤ 2 * denseBathRadius D ^ 4) :
    Real.log (denseBathBase D k (denseBathFraction D) Gz) ≤ -1 / (64 * (k : ℝ) ^ 2) := by
  let d : ℝ := D
  let κ : ℝ := k
  let s := denseBathFraction D
  change Real.log (denseBathBase d κ s Gz) ≤ -1 / (64 * κ ^ 2)
  obtain ⟨hsBound, hsOne, hsLog⟩ := denseBath_fraction_spec hD
  have hs₀ : 0 ≤ s := by linarith only [hsBound]
  have hd : 64 ≤ d := by dsimp only [d]; exact_mod_cast hD
  have hd₀ : 0 < d := by linarith
  have hκ : 0 < κ := by dsimp only [κ]; exact_mod_cast hk
  have hDκ : 11 * κ ≤ d := by dsimp only [κ, d]; exact_mod_cast hDk
  have hd₂ : 64 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd _
  have hRadius : 0 < denseBathRadius d := by unfold denseBathRadius; positivity
  have hEdge := (div_le_one hRadius).mpr (denseBath_edge_le_radius hd hs₀ hsOne.le hsLog)
  have hSpin := denseBathSpin_pos (show 0 < d ^ 2 by positivity)
  have hCav := denseBathCavity_pos (d := d ^ 2) (s := s) (by linarith)
  have hGPos : 0 < 1 + Gz := by positivity
  have hG' : Gz ≤ (2 * (7 / 4) ^ 4) / d ^ 2 := by
    refine hG.trans_eq ?_
    rw [denseBathRadius, div_pow, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring,
      Real.sq_sqrt hd₀.le]
    ring
  rw [denseBathBase, max_eq_left hEdge, one_pow, mul_one, denseBathArea]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hSpin]
  have hLogK := (mul_le_mul_of_nonneg_left (denseBath_log_spin_le (d := d ^ 2) (by positivity))
    (show 0 ≤ s / 2 by positivity)).trans (mul_le_mul_of_nonneg_right
      (show s / 2 ≤ 1 / 2 by linarith only [hsOne]) (show 0 ≤ 6 / d ^ 2 by positivity))
  have hLogC := denseBath_log_cavity_le_fifteen hd₂ hs₀ hsOne.le
  have hLogG := Real.log_le_sub_one_of_pos hGPos
  have hLoss : (95 / 144 : ℝ) ≤ s * Real.log 2 := by
    have h₁ : (95 / 96 : ℝ) * (2 / 3) ≤ s * (2 / 3) :=
      mul_le_mul_of_nonneg_right hsBound (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left denseBath_log_two_lower hs₀
    linarith only [h₁, h₂]
  have hLoss' : -s / (2 * κ ^ 2) * Real.log 2 ≤ -(95 / 288) / κ ^ 2 := by
    rw [show -s / (2 * κ ^ 2) * Real.log 2 = (-(s * Real.log 2) / 2) / κ ^ 2 by ring,
      div_le_div_iff_of_pos_right (by positivity)]
    linarith only [hLoss]
  have hGain : (18 + 2 * (7 / 4) ^ 4) / d ^ 2 ≤ (95 / 288 - 1 / 64) / κ ^ 2 := by
    have hDκ₂ := pow_le_pow_left₀ (show 0 ≤ 11 * κ by positivity) hDκ 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hd₀) (sq_pos_of_pos hκ)]
    nlinarith only [hDκ₂, sq_nonneg κ]
  rw [show -1 / (64 * κ ^ 2) = ((-1 : ℝ) / 64) / κ ^ 2 by ring]
  simp only [div_eq_mul_inv] at hLogK hLogC hG' hGain hLoss' ⊢
  linarith only [hLoss', hLogK, hLogC, hLogG, hG', hGain]

private theorem denseBath_polygon_end {n : ℕ} {word : Fin n → Fin 3} (h : isPolygon word) :
    (polygonDirections word).foldl (fun p d ↦ p + step d) 0 = 0 := by
  have hLast := h.1
  unfold polygonVertices at hLast
  rw [List.getLast?_tail, ite_eq_right (by simp [polygonDirections]), List.getLast?_scanl] at hLast
  exact Option.some.inj hLast

private theorem denseBath_polygon_last {n : ℕ} {u : Fin n → Fin 3} {r t : Fin 1 → Fin 3}
    (hr : isPolygon (Fin.append u r)) (ht : isPolygon (Fin.append u t)) : r = t := by
  have hrEnd := denseBath_polygon_end hr
  have htEnd := denseBath_polygon_end ht
  unfold polygonDirections at hrEnd htEnd
  rw [List.ofFn_fin_append, List.scanl_append] at hrEnd htEnd
  simp only [List.ofFn_succ, List.ofFn_zero,
    List.scanl_cons, List.scanl_nil, List.tail_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil] at hrEnd htEnd
  have hStep := add_left_cancel (add_right_cancel (hrEnd.trans htEnd.symm))
  have hStepInj : Function.Injective step := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have hTurnInj (d : Fin 4) : Function.Injective (turn d) := by
    fin_cases d <;> decide
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact hTurnInj _ (hStepInj hStep)

private theorem denseBath_polygonWords_le (n : ℕ) :
    (@Finset.filter (Fin (n + 1) → Fin 3) isPolygon (Classical.decPred _) Finset.univ).card ≤ 3 ^ n := by
  classical
  let cut (w : Fin (n + 1) → Fin 3) (i : Fin n) := w (i.castAdd 1)
  let endTurn (w : Fin (n + 1) → Fin 3) (i : Fin 1) := w (i.natAdd n)
  have hPrefix : Set.InjOn cut ↑((Finset.univ : Finset (Fin (n + 1) → Fin 3)).filter isPolygon) := by
    intro a ha b hb he
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2
    have eqA : Fin.append (cut a) (endTurn a) = a := Fin.append_castAdd_natAdd
    have eqB : Fin.append (cut b) (endTurn b) = b := Fin.append_castAdd_natAdd
    have hA' : isPolygon (Fin.append (cut a) (endTurn a)) := eqA.symm ▸ hA
    have hB' : isPolygon (Fin.append (cut a) (endTurn b)) := by rw [he, eqB]; exact hB
    have hSuffix : endTurn a = endTurn b := denseBath_polygon_last hA' hB'
    rw [← eqA, ← eqB, he, hSuffix]
  have hDec : @Finset.filter (Fin (n + 1) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
      Finset.univ.filter (isPolygon (k := n + 1)) := Finset.filter_congr_decidable _ _ _
  rw [hDec]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_le_card_of_injOn cut (fun _ _ ↦ Finset.mem_univ _) hPrefix)

private theorem denseBath_polygonCount_add_three_le (n : ℕ) :
    elementaryPolygonCount (n + 3) ≤ 2187 * 3 ^ (2 * n) := by
  classical
  unfold elementaryPolygonCount
  rw [show 2 * (n + 3) + 2 = (2 * n + 7) + 1 by omega]
  have hDec : @Finset.filter (Fin ((2 * n + 7) + 1) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
      Finset.univ.filter (isPolygon (k := (2 * n + 7) + 1)) := Finset.filter_congr_decidable _ _ _
  rw [← hDec]
  simpa [pow_add, mul_comm] using denseBath_polygonWords_le (2 * n + 7)

set_option maxHeartbeats 4000000 in
private theorem denseBath_polygonCount_two : elementaryPolygonCount 2 = 7 := by decide +kernel

theorem denseBath_summable_elementaryPolygonWeights {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 7 / 32) :
    Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)) := by
  have hSmall : 9 * z ^ 2 < 1 := by
    have h₂ := pow_le_pow_left₀ hz hz' 2
    norm_num at h₂
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((summable_geometric_of_lt_one (by positivity) hSmall).mul_left (9 * z ^ 4))
  intro n
  calc
    _ ≤ (3 : ℝ) ^ (2 * n + 2) * z ^ (2 * n + 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast elementaryPolygonCount_le n) (by positivity)
    _ = _ := by rw [pow_add (3 : ℝ), pow_mul (3 : ℝ), pow_add z, pow_mul z, mul_pow]; ring

/-- The contour sum of the manuscript at every radius (z le 7/32).
The last variable heading is fixed by closure. -/
theorem denseBath_elementaryPolygonSeries_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 7 / 32) :
    0 ≤ elementaryPolygonSeries z ∧ elementaryPolygonSeries z ≤ 2 * z ^ 4 := by
  let w (n : ℕ) := (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)
  let g (n : ℕ) := 2187 * z ^ 10 * (9 * z ^ 2) ^ n
  have h₂ := pow_le_pow_left₀ hz hz' 2
  have h₄ := pow_le_pow_left₀ hz hz' 4
  have h₆ := pow_le_pow_left₀ hz hz' 6
  have hz₂ : 0 ≤ 9 * z ^ 2 := by positivity
  have hSmall : 9 * z ^ 2 < 1 := by norm_num at h₂; linarith
  have hGeom : Summable g := (summable_geometric_of_lt_one hz₂ hSmall).mul_left _
  have hw : Summable w := denseBath_summable_elementaryPolygonWeights hz hz'
  have hBound (n : ℕ) : w (n + 3) ≤ g n := by
    dsimp only [w, g]
    calc
      _ ≤ (2187 * (3 : ℝ) ^ (2 * n)) * z ^ (2 * (n + 3) + 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast denseBath_polygonCount_add_three_le n) (by positivity)
      _ = _ := by
        rw [show 2 * (n + 3) + 4 = 2 * n + 10 by omega, pow_add z, pow_mul z, pow_mul (3 : ℝ), mul_pow]
        norm_num
        ring
  have hTail : Summable (fun n ↦ w (n + 3)) := (summable_nat_add_iff 3).mpr hw
  have hSeries := hTail.tsum_le_tsum hBound hGeom
  change (∑' n, w (n + 3)) ≤ ∑' n, 2187 * z ^ 10 * (9 * z ^ 2) ^ n at hSeries
  rw [tsum_mul_left, tsum_geometric_of_lt_one hz₂ hSmall, ← div_eq_mul_inv] at hSeries
  change 0 ≤ ∑' n, w n ∧ (∑' n, w n) ≤ _
  refine ⟨tsum_nonneg (fun _ ↦ by dsimp only [w]; positivity), ?_⟩
  rw [← hw.sum_add_tsum_nat_add 3]
  calc
    _ ≤ (∑ n ∈ Finset.range 3, w n) + 2187 * z ^ 10 / (1 - 9 * z ^ 2) :=
      add_le_add_right hSeries _
    _ = z ^ 4 * (1 + 2 * z ^ 2 + 7 * z ^ 4 + 2187 * z ^ 6 / (1 - 9 * z ^ 2)) := by
      norm_num [w, Finset.sum_range_succ, elementaryPolygonCount_zero, elementaryPolygonCount_one,
        denseBath_polygonCount_two]
      ring
    _ ≤ z ^ 4 * 2 := by
      gcongr
      have hRatio : 2187 * z ^ 6 / (1 - 9 * z ^ 2) ≤ 3 / 4 := by
        rw [div_le_iff₀ (sub_pos.mpr hSmall)]
        norm_num at h₂ h₆
        linarith only [h₂, h₆]
      norm_num at h₂ h₄
      linarith only [h₂, h₄, hRatio]
    _ = _ := mul_comm _ _

theorem denseBath_radius_spec {d : ℝ} (hd : 64 ≤ d) :
    0 < denseBathRadius d ∧ denseBathRadius d ≤ 7 / 32 := by
  have hd0 : 0 < d := by linarith
  have hRoot := Real.sqrt_le_sqrt hd
  norm_num at hRoot
  unfold denseBathRadius
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem denseBath_area_pos {d k s : ℝ} (hd : 64 ≤ d) : 0 < denseBathArea d k s := by
  have hd0 : 0 < d := by linarith
  have hSquare : (64 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
  have hSpin := denseBathSpin_pos (show 0 < d ^ 2 by positivity)
  have hCav := denseBathCavity_pos (d := d ^ 2) (s := s) (by linarith)
  unfold denseBathArea
  positivity

theorem denseBath_edge_pos {d s : ℝ} (hd : 64 ≤ d) : 0 < denseBathEdge d s := by
  have hd0 : 0 < d := by linarith
  have hSquare : (64 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
  have hSpin := denseBathSpin_pos hd0
  have hCav₁ := denseBathCavity_pos (d := d) (s := s) (by linarith)
  have hCav₂ := denseBathCavity_pos (d := d ^ 2) (s := s) (by linarith)
  unfold denseBathEdge
  positivity

/-- Certificate for the dense-bath contractive base at (Dgemax(64,11k)).
The bound includes the actual elementary polygon series. -/
theorem denseBath_base_le_exp {D k : ℕ} (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    denseBathBase D k (denseBathFraction D) (elementaryPolygonSeries (denseBathRadius D)) ≤
      Real.exp (-1 / (64 * (k : ℝ) ^ 2)) := by
  have h64 : 64 ≤ D := le_max_left _ _ |>.trans hD
  have hDk : 11 * k ≤ D := le_max_right _ _ |>.trans hD
  have h64' : (64 : ℝ) ≤ D := by exact_mod_cast h64
  obtain ⟨hRadius, hSmall⟩ := denseBath_radius_spec h64'
  obtain ⟨hG₀, hG⟩ := denseBath_elementaryPolygonSeries_le hRadius.le hSmall
  have hLog := denseBath_log_base_le_of_polygon hk h64 hDk hG₀ hG
  have hArea : 0 < denseBathArea D k (denseBathFraction D) := denseBath_area_pos h64'
  have hPos : 0 < denseBathBase D k (denseBathFraction D) (elementaryPolygonSeries (denseBathRadius D)) := by
    unfold denseBathBase
    exact mul_pos (by positivity) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  simpa only [Real.exp_log hPos] using Real.exp_le_exp.mpr hLog

end PEPSProofs.ReadoutBorn

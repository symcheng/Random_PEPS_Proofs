import PEPSProofs.CheckerboardSignedMoment

/-! Unrounded one-site inequalities for white generation, main.tex 10575–10580. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
  (H U B : Finset V)

/-- The initial white site uses the minimum before rounding. At the intermediate
black arms the two square roots are added before the next finite Minkowski step. -/
def cbGenerationCharge (b : Bool) (o t : ℕ) (X Y : ℝ) : ℝ :=
  let A := (matrixPrice b o t : ℝ)
  let B := (scalarPrice b o t : ℝ)
  if b then (Real.sqrt (A * X) + Real.sqrt (B * Y)) ^ 2
  else A * X + B * Y +
    2 * min (Real.sqrt (A * B)) (373 / (100 * (rows b o t : ℝ)) * A) * Real.sqrt (X * Y)

theorem cbGeneration_prices_nonneg (b : Bool) (o t : ℕ) :
    0 ≤ (matrixPrice b o t : ℝ) ∧ 0 ≤ (scalarPrice b o t : ℝ) := by
  have hh := cbMixed_haar_nonneg b o t
  constructor
  · unfold matrixPrice
    split
    · norm_num
    · push_cast
      exact div_nonneg (mul_nonneg (by exact_mod_cast rootUpper_nonneg _) (by positivity)) (by positivity)
  · unfold scalarPrice
    split
    · norm_num
    · rw [Rat.cast_div, Rat.cast_mul]
      exact div_nonneg (mul_nonneg (by exact_mod_cast rootUpper_nonneg _) hh) (by positivity)

theorem cbGeneration_white_cross {A B M S C X Y : ℝ} {k : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hM : 0 ≤ M) (hS : 0 ≤ S) (hc : C ^ 2 ≤ M * S)
    (hm : M ≤ A * X) (hs : S ≤ B * Y)
    (he : -(2 * C) ≤ 373 / (50 * (k : ℝ)) * A * Real.sqrt (X * Y)) :
    -(2 * C) ≤ 2 * min (Real.sqrt (A * B)) (373 / (100 * (k : ℝ)) * A) * Real.sqrt (X * Y) := by
  have hl := hc.trans (mul_le_mul hm hs hS (hM.trans hm))
  rw [mul_mul_mul_comm] at hl
  have hroot := Real.le_sqrt_of_sq_le (show (-C) ^ 2 ≤ A * B * (X * Y) by rwa [neg_sq])
  rw [Real.sqrt_mul (mul_nonneg ha hb)] at hroot
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  refine le_min (by linarith only [hroot]) ?_
  convert he using 1
  ring

theorem cbGeneration_black_prices (m : Bool) {o t : ℕ} (ho : 0 < o) (hf : o + t < 4) :
    (matrixPrice m o t : ℝ) ≤ matrixPrice true o t ∧
    (scalarPrice m o t : ℝ) ≤ scalarPrice true o t := by
  cases m
  · obtain ⟨ha, hb, _⟩ := checkerboard_unmeasured_black_prices o t ho hf
    obtain ⟨h₁, h₂⟩ := cbGeneration_prices_nonneg false o t
    exact ⟨by linarith only [ha, h₁], by linarith only [hb, h₂]⟩
  · exact ⟨le_rfl, le_rfl⟩

theorem cbGeneration_triangle {M S C X Y : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hc : C ^ 2 ≤ M * S) (hm : M ≤ X) (hs : S ≤ Y) :
    M - 2 * C + S ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
  have hr := Real.le_sqrt_of_sq_le (show (-C) ^ 2 ≤ X * Y by
    rw [neg_sq]
    exact hc.trans (mul_le_mul hm hs hS (hM.trans hm)))
  rw [Real.sqrt_mul (hM.trans hm)] at hr
  rw [add_sq, Real.sq_sqrt (hM.trans hm), Real.sq_sqrt (hS.trans hs)]
  linarith only [hm, hs, hr]

theorem cbGeneration_mixed {p : ℕ} (hp : 2 ≤ p) (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (hf : (c.freshNeighbors x).Nonempty) (hH : ∀ v ∈ H, black v = true)
    (hu : x ∈ U) (hb : x ∈ B) (h : CheckerboardMixedMoments c black x hx H U B p) :
    checkerboardCutMean 6 c H U B p ≤
      cbGenerationCharge (black x) (c.profile x).1 (c.profile x).2
        (checkerboardInputMean 6 c x hx H U B p true) (checkerboardScalarInput c black x hx H U B p) := by
  let _ : NeZero p := ⟨by omega⟩
  let o := (c.profile x).1
  let t := (c.profile x).2
  let m := decide (x ∈ H)
  have ho : 0 < o := c.selectedEndpoints_profile_pos x hsel
  have ht : o + t < 4 := by
    have hsum := c.profile_fresh_sum x
    have hpos := Finset.card_pos.mpr hf
    dsimp only [o, t]
    omega
  obtain ⟨hm, hs, hc⟩ := h
  obtain ⟨he, hM, hS, hC⟩ := checkerboard_selected_squares (by decide : 4 ≤ 6) hp
    c x hx hsel H U B hu hb
  have hX := checkerboard_input_nonneg (D := 6) (p := p) c x hx H U B true
  have hY := checkerboard_scalar_input_nonneg c black x hx H U B p
  obtain ⟨hA, hB⟩ := checkerboard_rates_le m o t ho ht
  rw [he]
  cases hcol : black x
  · have hn : x ∉ H := fun hxH ↦ Bool.false_ne_true (hcol.symm.trans (hH x hxH))
    have hmf : m = false := decide_eq_false hn
    have hsg := hc (hmf.trans hcol.symm) (by simp [show decide (x ∈ H) = false from hmf])
    have hma := hm.trans (mul_le_mul_of_nonneg_right hA hX)
    have hsb := hs.trans (mul_le_mul_of_nonneg_right hB hY)
    change decide (x ∈ H) = false at hmf
    simp only [m, hmf] at hma hsb hsg hA
    obtain ⟨ha, hb'⟩ := cbGeneration_prices_nonneg false o t
    simp only [cbGenerationCharge, Bool.false_eq_true, ite_false]
    rw [sub_eq_add_neg, add_right_comm]
    refine add_le_add (add_le_add hma hsb) (cbGeneration_white_cross ha hb' hM hS hC hma hsb (hsg.trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) (Real.sqrt_nonneg _)
  · obtain ⟨ha, hb'⟩ := cbGeneration_black_prices m ho ht
    exact cbGeneration_triangle hM hS hC (hm.trans (mul_le_mul_of_nonneg_right (hA.trans ha) hX))
      (hs.trans (mul_le_mul_of_nonneg_right (hB.trans hb') hY))

theorem cbGeneration_charge_scale (b : Bool) (o t : ℕ) (X Y r : ℝ) (hr : 0 ≤ r) :
    cbGenerationCharge b o t (r * X) (r * Y) = r * cbGenerationCharge b o t X Y := by
  cases b
  · have he : Real.sqrt (r * X * (r * Y)) = r * Real.sqrt (X * Y) := by
      rw [show r * X * (r * Y) = r ^ 2 * (X * Y) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
    simp only [cbGenerationCharge, Bool.false_eq_true, ite_false, he]
    ring
  · have hs (A x : ℝ) : Real.sqrt (A * (r * x)) = Real.sqrt r * Real.sqrt (A * x) := by
      rw [mul_left_comm A, Real.sqrt_mul hr]
    simp only [cbGenerationCharge, ite_true, hs]
    rw [← mul_add, mul_pow, Real.sq_sqrt hr]

def cbGenerationStep (f : Cut G → ℝ) : ℝ :=
  let o := (c.profile x).1
  let t := (c.profile x).2
  let X := ∑ J : Inputs c x, f (c.child x J.val true) / (inputDivisor c x J : ℝ)
  let Y := (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
    ∑ J : Inputs c x, f (c.child x J.val false) / (inputDivisor c x J : ℝ)
  if spectators c x = ∅ then (signedPrice (black x) o t : ℝ) * X
  else cbGenerationCharge (black x) o t X Y

theorem cbGeneration_scale (f : Cut G → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    cbGenerationStep c black x (fun a ↦ r * f a) = r * cbGenerationStep c black x f := by
  have hs (k : Bool) :
      (∑ J : Inputs c x, r * f (c.child x J.val k) / (inputDivisor c x J : ℝ)) =
      r * ∑ J : Inputs c x, f (c.child x J.val k) / (inputDivisor c x J : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ mul_div_assoc _ _ _
  simp only [cbGenerationStep, hs]
  split
  · exact mul_left_comm _ _ _
  · rw [mul_left_comm _ r, cbGeneration_charge_scale _ _ _ _ _ _ hr]

theorem cbGeneration_congr {f g : Cut G → ℝ}
    (he : ∀ (J : Inputs c x) (k : Bool), f (c.child x J.val k) = g (c.child x J.val k)) :
    cbGenerationStep c black x f = cbGenerationStep c black x g := by
  simp only [cbGenerationStep, he]

theorem cbGeneration_charge_nonneg (b : Bool) (o t : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ cbGenerationCharge b o t X Y := by
  obtain ⟨ha, hb⟩ := cbGeneration_prices_nonneg b o t
  dsimp only [cbGenerationCharge]
  split
  · exact sq_nonneg _
  · exact add_nonneg (add_nonneg (mul_nonneg ha hX) (mul_nonneg hb hY))
      (mul_nonneg (mul_nonneg (by norm_num) (le_min (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) ha))) (Real.sqrt_nonneg _))

theorem cbGeneration_step_nonneg (f : Cut G → ℝ) (hf : ∀ a, 0 ≤ f a)
    (ho : 0 < (c.profile x).1) (ht : (c.profile x).1 + (c.profile x).2 < 4) :
    0 ≤ cbGenerationStep c black x f := by
  have hsum (k : Bool) :
      0 ≤ ∑ J : Inputs c x, f (c.child x J.val k) / (inputDivisor c x J : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (hf _) (by positivity)
  dsimp only [cbGenerationStep]
  split
  · have hp : ∀ (b : Bool) (i j : Fin 4), 0 < i.val → i.val + j.val < 4 →
        0 ≤ signedPrice b i.val j.val := by decide +kernel
    apply mul_nonneg _ (hsum true)
    exact_mod_cast hp (black x) ⟨(c.profile x).1, by omega⟩ ⟨(c.profile x).2, by omega⟩ ho ht
  · exact cbGeneration_charge_nonneg _ _ _ (hsum true)
      (mul_nonneg (cbWard_spectator_nonneg c black x) (hsum false))

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem cbGeneration_torus {p : ℕ} (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset TV)
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hf : (c.freshNeighbors x).Nonempty) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B p
    raw c ≤ cbGenerationStep c (checkerboardSevenBlack hEven phase) x raw := by
  intro raw
  let _ : NeZero p := ⟨by omega⟩
  let hx := c.root_not_removed x (c.selectedEndpoints_profile_pos x hsel)
  have h := cbSigned_torus_moments_rows hp hEven phase H B hH c x hsel hb hsub hall hf
  by_cases hs : spectators c x = ∅
  · have he := checkerboard_signed_of_curvature_rows hp c _ x hx hsel (torus_degree_four x) hf hs
      H Finset.univ B hH (Finset.mem_univ _) hb (h.2 hs)
    rw [checkerboard_input_six_rows hp] at he
    simpa only [cbGenerationStep, ite_eq_left hs, raw] using he
  · have he := cbGeneration_mixed c _ x hx H Finset.univ B hp hsel (torus_degree_four x) hf hH
      (Finset.mem_univ _) hb (h.1 hs)
    unfold checkerboardScalarInput at he
    rw [checkerboard_input_six_rows hp, checkerboard_input_six_rows hp] at he
    simpa only [cbGenerationStep, ite_eq_right hs, raw] using he

end PEPSProofs.ReadoutBorn

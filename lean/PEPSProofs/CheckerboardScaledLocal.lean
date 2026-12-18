import PEPSProofs.CheckerboardScaledBorn
import PEPSProofs.CheckerboardScaledCurve
import PEPSProofs.CheckerboardScaledScalar
import PEPSProofs.CheckerboardGenerationCharge

/-! Combine both bounds in fd:eq:checker6AB for star and white updates.
No assumption on the sign of the cross term is needed.
Apply the curvature estimate to a single untraced leg with no spectators. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut)
open CheckerboardStar (endpointHaar spectators matrixPrice scalarPrice signedPrice crossPrice
  unconditionedPrice)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem normalize_square {m v a W : ℝ} {r A : ℚ}
    (hW : 0 < W) (hr : 0 < (r : ℝ)) (hA : 0 ≤ r * A)
    (hm : m ≤ (A : ℝ) * v) (hv : v ≤ W * (r : ℝ) * a) :
    m / W ≤ ((r * A : ℚ) : ℝ) * a := by
  have h : 0 ≤ (A : ℝ) := nonneg_of_mul_nonneg_right
    (by exact_mod_cast hA : (0 : ℝ) ≤ (r : ℝ) * (A : ℝ)) hr
  rw [div_le_iff₀ hW, Rat.cast_mul]
  exact hm.trans ((mul_le_mul_of_nonneg_left hv h).trans_eq (by ring))

def mix (b : Bool) (o t : ℕ) (a z : ℝ) :=
  (matrixPrice b o t : ℝ) * a + (scalarPrice b o t : ℝ) * z +
    (crossPrice b o t : ℝ) * Real.sqrt (a * z)

theorem mixed_normalize {D o t : ℕ} {b : Bool} (hf : fits D b o t)
    {a z M S Z W v v₁ : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hm : 0 ≤ M) (hs : 0 ≤ S) (hc : Z ^ 2 ≤ M * S)
    (hM : M ≤ (matrix D b o t : ℝ) * v) (hS : S ≤ (scalar D b o t : ℝ) * v₁)
    (hv : v ≤ W * (R b o t : ℝ) * a)
    (hv₁ : v₁ ≤ W * (R b o t : ℝ) * (discount D o t : ℝ) * z) :
    (M - 2 * Z + S) / W ≤ mix b o t a z ∧
    (M - 2 * Z + S) / W ≤ cbGenerationCharge b o t a z := by
  have hr : 0 < (R b o t : ℝ) := ratio_pos _ _ _ _
  have hd : 0 < (discount D o t : ℝ) := by unfold discount; split <;> norm_num
  have hd' : 0 < ((R b o t * discount D o t : ℚ) : ℝ) := by
    rw [Rat.cast_mul]
    exact mul_pos hr hd
  rw [mul_assoc W, ← Rat.cast_mul] at hv₁
  have hc' : (Z / W) ^ 2 ≤ M / W * (S / W) := by
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hc (sq_nonneg _)
  have h := row_comparison hf ha hz (div_nonneg hm hW.le) (div_nonneg hs hW.le) hc'
    (normalize_square hW hr hf.2.1 hM hv) (normalize_square hW hd' hf.2.2.2.1 hS hv₁)
  rw [add_div, sub_div, mul_div_assoc]
  refine ⟨h.1, ?_⟩
  unfold cbGenerationCharge
  dsimp only
  split
  · exact h.2.1
  exact h.2.2

theorem signed_nonneg (b : Bool) (o t : ℕ) : 0 ≤ (signedPrice b o t : ℝ) := by
  have h₀ : 1 ≤ (CheckerboardStar.rows b o t : ℝ) := by
    have h : 0 < CheckerboardStar.rows b o t := by
      cases b <;> simp [CheckerboardStar.rows, CheckerboardStar.physicalRows]
    exact_mod_cast h
  rw [signedPrice]
  split
  · cases b <;> norm_num
  obtain ⟨ha, hb⟩ := cbGeneration_prices_nonneg b o t
  push_cast
  refine add_nonneg (mul_nonneg ha (by positivity)) (mul_nonneg hb ?_)
  apply sub_nonneg.mpr
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one h₀

theorem signed_normalize {D o t : ℕ} {b : Bool} (hf : fits D b o t)
    {a M S Z W v q : ℝ} (hW : 0 < W) (hq : q ≤ 1) (hv₀ : 0 ≤ v)
    (hm : 0 ≤ M) (hs : 0 ≤ S) (hc : Z ^ 2 ≤ M * S)
    (hM : M ≤ (matrix D b o t : ℝ) * v) (hS : S ≤ (scalar D b o t : ℝ) * (q * v))
    (hv : v ≤ W * (R b o t : ℝ) * a)
    (h₁ : o = 1 → t = 0 → M - 2 * Z + S ≤ (localHaar D b o t : ℝ) *
      (unconditionedPrice (localRows D b o t) (localRows D false o t) : ℝ) * v) :
    (M - 2 * Z + S) / W ≤ (signedPrice b o t : ℝ) * a := by
  have hr : 0 < (R b o t : ℝ) := ratio_pos _ _ _ _
  have hd : 0 < (discount D o t : ℝ) := by unfold discount; split <;> norm_num
  have hh : 0 ≤ (scalar D b o t : ℝ) :=
    nonneg_of_mul_nonneg_right (by
      rw [← Rat.cast_mul, ← Rat.cast_mul]
      exact (Rat.cast_nonneg (K := ℝ)).mpr hf.2.2.2.1) (mul_pos hr hd)
  have h := signed_comparison hf hv₀ hm hs hc hM
    (hS.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv₀ hq) hh)) h₁ hr.le
  rw [div_le_iff₀ hW, ← mul_le_mul_iff_right₀ hr]
  refine h.trans ((mul_le_mul_of_nonneg_left hv (signed_nonneg b o t)).trans_eq ?_)
  ring

theorem physical_le {D p : ℕ} [NeZero D] (hD : 7 ≤ D) (hp : 3 ≤ p)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (H U B : Finset TV)
    (black : TV → Bool) (hH : ∀ v ∈ H, black v = true)
    (hs : x ∈ c.selectedEndpoints) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) :
    let E := checkerboardLocalMean D c x hx H U B p
    let o := (c.profile x).1
    let t := (c.profile x).2
    let b := black x
    let V := checkerboardInputMean D c x hx H U B p true
    let V₁ := checkerboardInputMean D c x hx H U B p false
    E cbMatrix ≤ (matrix D b o t : ℝ) * V ∧
    E cbScalar ≤ (scalar D b o t : ℝ) * (spectator hD hp c x H * V₁) ∧
    (spectators c x = ∅ → o = 1 → t = 0 →
      mean D p H U B c ≤ (localHaar D b o t : ℝ) *
        (unconditionedPrice (localRows D b o t) (localRows D false o t) : ℝ) * V) := by
  have hmeas : decide (x ∈ H) = true → black x = true :=
    fun he ↦ hH x (of_decide_eq_true he)
  have ht := born_prices hD hp (c.selectedEndpoints_profile_pos _ hs) (c.profile x).2
    (black x) (decide (x ∈ H)) hmeas
  simp only [decide_eq_true_eq] at ht
  obtain ⟨ha, hb, hf⟩ := ht
  have hn := checkerboard_input_nonneg (D := D) (p := p) c x hx H U B
  have hw : 0 ≤ spectator hD hp c x H := FrontierHaar.boundaryFactor_nonneg _
  have hm := matrix_square c x hx H U B hD (by omega : 1 < p) hs (hU hs) (hB hs)
  have hscalar := scalar_square c x hx H U B hD hp hs hU hB
  refine ⟨hm.trans (mul_le_mul_of_nonneg_right ha (hn true)), hscalar.trans
    (mul_le_mul_of_nonneg_right hb (mul_nonneg hw (hn false))), ?_⟩
  intro he _ _
  have hcurve := curve_square c x hx H U B (by omega : 5 ≤ D) (by omega : 2 ≤ p)
    (c.selectedEndpoints_profile_pos _ hs) (hU hs) (hB hs) he
  refine hcurve.trans (mul_le_mul_of_nonneg_right ?_ (hn true))
  rw [← Rat.cast_mul]
  exact (Rat.cast_le (K := ℝ)).mpr hf

theorem updates_of_prices [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (hx : x ∉ c.removed) (hs : x ∈ c.selectedEndpoints) (H U B : Finset TV)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (ht : (c.profile x).1 + (c.profile x).2 < 4)
    (hf : fits D (black x) (c.profile x).1 (c.profile x).2) :
    let raw := normalized (mean D p H U B) black
    let a := X D p H U B c black x
    let z := Y D p H U B c black x
    let o := (c.profile x).1
    let t := (c.profile x).2
    raw c ≤ mix (black x) o t a z ∧ raw c ≤ cbGenerationStep c black x raw ∧
      (spectators c x = ∅ → raw c ≤ (signedPrice (black x) o t : ℝ) * a) := by
  intro raw a z o t
  obtain ⟨he, hm, hs₀, hz⟩ := checkerboard_selected_squares (by omega : 4 ≤ D)
    (by omega : 1 < p) c x hx hs H U B (hU hs) (hB hs)
  change mean D p H U B c = _ at he
  obtain ⟨hM, hS, h₁⟩ := physical_le hD hp c x hx H U B black hH hs hU hB
  have ha : 0 ≤ a := X_nonneg c black x H U B
  have hv := matrix_mean hD hp c black x hx hs H U B hc
  have hraw : raw c = _ := congrArg (fun r ↦ r / scale c black) he
  have hgen : cbGenerationStep c black x raw =
      if spectators c x = ∅ then (signedPrice (black x) o t : ℝ) * a
      else cbGenerationCharge (black x) o t a z := rfl
  rw [hgen, hraw]
  by_cases hR : spectators c x = ∅
  · rw [ite_eq_left hR]
    rw [← checkerboard_input_mean_no_spectators (by omega : 1 < p) c x hx hR] at hS
    have hsig := signed_normalize hf (scale_pos c black)
      (spectator_empty hD hp c black x H hH hR)
      (checkerboard_input_nonneg c x hx H U B true) hm hs₀ hz hM hS hv
      (fun h₀ ht ↦ he ▸ h₁ hR h₀ ht)
    refine ⟨hsig.trans ?_, hsig, fun _ ↦ hsig⟩
    have hy : z = a := Y_eq_X c black x H U B hR
    rw [hy, mix, Real.sqrt_mul_self ha, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (checkerboard_empty_row_comparison _ o t (c.selectedEndpoints_profile_pos x hs) ht) ha
  rw [ite_eq_right hR]
  have hv₁ := scalar_mean hD hp c black x hx hs H U B hc hH (Finset.nonempty_iff_ne_empty.mpr hR)
  have hmix := mixed_normalize hf (scale_pos c black) ha (Y_nonneg c black x H U B)
    hm hs₀ hz hM hS hv hv₁
  exact ⟨hmix.1, hmix.2, fun he ↦ (hR he).elim⟩

/-- Combine the finite price comparisons and the original Gaussian integrals. -/
theorem fresh_updates [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hD' : D ≤ 12) (hp : 3 ≤ p) (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (hx : x ∉ c.removed) (hs : x ∈ c.selectedEndpoints) (H U B : Finset TV)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (hf : (c.freshNeighbors x).Nonempty) :
    let raw := normalized (mean D p H U B) black
    let a := X D p H U B c black x
    let z := Y D p H U B c black x
    let o := (c.profile x).1
    let t := (c.profile x).2
    raw c ≤ mix (black x) o t a z ∧ raw c ≤ cbGenerationStep c black x raw ∧
      (spectators c x = ∅ → raw c ≤ (signedPrice (black x) o t : ℝ) * a) := by
  have hsum := (c.profile_fresh_sum x).trans (torus_degree_four x)
  have hpos := Finset.card_pos.mpr hf
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by omega
  exact updates_of_prices hD hp c black x hx hs H U B hc hH hU hB ht
    (finite_prices hD hD' (black x) (c.selectedEndpoints_profile_pos _ hs) ht)

end PEPSProofs.ReadoutBorn.CheckerboardScale

import PEPSProofs.CheckerboardSquareIntegrability
import PEPSProofs.CheckerboardCurvatureCertificate
import PEPSProofs.CheckerboardStarNormalizedCharge
import PEPSProofs.FiveFullTorusBridge

/-! From actual local moments to the three prices used by the qubit
distance induction. The analytic moment bounds are explicit inputs. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar

/-- The exceptional curvature series is used only if the site is actually
measured. An unmeasured black site uses all physical rows. -/
def checkerboardCurvature (measured : Bool) (o t : ℕ) :=
  if measured = true ∧ o = 1 ∧ t = 0 then
    blackCurvaturePrice 6 12 (276 / 1000) (113 / 1000)
  else haar measured o t * unconditionedPrice (rows measured o t) (rows false o t)

theorem checkerboard_curvature_le (b : Bool) (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    checkerboardCurvature b o t ≤ signedPrice b o t := by
  by_cases h : o = 1 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h
    cases b
    · exact singletonCurvature_prices.1.le
    · exact singletonCurvature_prices.2.2.le
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho.ne'
  rw [checkerboardCurvature, ite_eq_right (fun hit ↦ h hit.2)]
  exact unconditionedPrice_le_signedPrice b ⟨u, by omega⟩ ⟨t, by omega⟩
    (by dsimp; omega) (by dsimp; omega)

theorem checkerboard_physical_prices (m b : Bool) (hm : m = true → b = true)
    (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    (matrixPrice m o t : ℝ) ≤ matrixPrice b o t ∧
    (scalarPrice m o t : ℝ) ≤ scalarPrice b o t ∧
    (crossPrice m o t : ℝ) ≤ crossPrice b o t ∧
    (checkerboardCurvature m o t : ℝ) ≤ signedPrice b o t := by
  have ha : (checkerboardCurvature m o t : ℝ) ≤ signedPrice m o t := by
    exact_mod_cast checkerboard_curvature_le m o t ho hf
  by_cases he : m = b
  · subst b
    exact ⟨le_rfl, le_rfl, le_rfl, ha⟩
  have hmb : m = false ∧ b = true := by cases m <;> cases b <;> simp_all
  obtain ⟨rfl, rfl⟩ := hmb
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho.ne'
  have h := ordinaryLeBlackExact ⟨u, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega)
  simp only [rationalTariff] at h
  refine ⟨?_, ?_, ?_, ha.trans ?_⟩
  · exact_mod_cast h.2.2.1
  · exact_mod_cast h.2.2.2.1
  · exact_mod_cast h.2.2.2.2.1
  · exact_mod_cast h.2.2.2.2.2

/-- Matrix and scalar coefficients before rounding in fd:eq:checker6AB.
The measured three-input exception uses the separate joint moment bounds. -/
def checkerboardMatrixRate (m : Bool) (o t : ℕ) : ℝ :=
  if m = true ∧ o = 1 ∧ t = 0 then 1076 / 1000 else
    let k := rows m o t
    let k₀ := rows false o t
    (haar m o t : ℝ) * (1 - 1 / (k : ℝ) ^ 2) *
      Real.sqrt ((inverseSecond k : ℝ) * inverseSecond k₀)

def checkerboardScalarRate (m : Bool) (o t : ℕ) : ℝ :=
  if m = true ∧ o = 1 ∧ t = 0 then 210 / 1000 else
    let k := rows m o t
    let k₀ := rows false o t
    (haar m o t : ℝ) / k *
      Real.sqrt ((inverseSecond k : ℝ) * inverseSecond k₀ * (1 + 2 / (k : ℝ)) * (1 + 2 / (k₀ : ℝ)))

theorem checkerboard_sqrt_upper (a : ℚ) : Real.sqrt (a : ℝ) ≤ (rootUpper a : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · exact_mod_cast rootUpper_nonneg a
  · exact_mod_cast le_rootUpper_sq a

theorem checkerboard_matrix_factor (m : Bool) (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    (haar m o t : ℝ) * (1 - 1 / (rows m o t : ℝ) ^ 2) =
      (35 / 36 : ℝ) ^ o / (physicalRows m * 6 ^ t : ℕ) := by
  have h : ∀ (b : Bool) (i j : Fin 4), 0 < i.val → i.val + j.val < 4 →
      haar b i.val j.val * (1 - 1 / (rows b i.val j.val : ℚ) ^ 2) =
        (35 / 36 : ℚ) ^ i.val / (physicalRows b * 6 ^ j.val : ℕ) := by
    decide +kernel
  have he := congrArg (fun r : ℚ ↦ (r : ℝ)) (h m ⟨o, by omega⟩ ⟨t, by omega⟩ ho hf)
  push_cast at he ⊢
  exact he

theorem checkerboard_rates_le (m : Bool) (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    checkerboardMatrixRate m o t ≤ (matrixPrice m o t : ℝ) ∧
    checkerboardScalarRate m o t ≤ (scalarPrice m o t : ℝ) := by
  by_cases he : m = true ∧ o = 1 ∧ t = 0
  · obtain ⟨rfl, rfl, rfl⟩ := he
    norm_num [checkerboardMatrixRate, checkerboardScalarRate, matrixPrice, scalarPrice]
  have hb : (m && (o == 1) && (t == 0)) ≠ true := by simpa [and_assoc] using he
  let k := rows m o t
  let k₀ := rows false o t
  have hh : 0 ≤ (haar m o t : ℝ) := by unfold haar; split <;> positivity
  constructor
  · simp only [checkerboardMatrixRate, matrixPrice, ite_eq_right he, ite_eq_right hb]
    rw [checkerboard_matrix_factor m o t ho hf]
    have h := checkerboard_sqrt_upper (inverseSecond k * inverseSecond k₀)
    rw [Rat.cast_mul] at h
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_natCast, mul_comm _ (Real.sqrt _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
  · simp only [checkerboardScalarRate, scalarPrice, ite_eq_right he, ite_eq_right hb]
    have h := checkerboard_sqrt_upper
      (inverseSecond k * inverseSecond k₀ * (1 + 2 / (k : ℚ)) * (1 + 2 / (k₀ : ℚ)))
    push_cast at h ⊢
    rw [mul_comm _ (Real.sqrt _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hh) (by positivity)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def checkerboardScalarInput (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ := 2) :=
  (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
    checkerboardInputMean 6 c x hx H U B p false

theorem checkerboard_scalar_input_nonneg (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∉ c.removed) (H U B : Finset V) (p : ℕ := 2) :
    0 ≤ checkerboardScalarInput c black x hx H U B p := by
  refine mul_nonneg (Finset.prod_nonneg fun y _ ↦ ?_) (checkerboard_input_nonneg c x hx H U B false)
  exact_mod_cast endpointHaar_nonneg c black y

/-- For a black site outside the history the two physical rows are
both present. Their lower costs absorb the entire cross term. -/
theorem checkerboard_unmeasured_black_prices (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    (5 / 3 : ℝ) * matrixPrice false o t ≤ matrixPrice true o t ∧
    (5 / 2 : ℝ) * scalarPrice false o t ≤ scalarPrice true o t ∧
    0 ≤ (crossPrice true o t : ℝ) := by
  have h : ∀ (i j : Fin 4), 0 < i.val → i.val + j.val < 4 →
      5 / 3 * matrixPrice false i.val j.val ≤ matrixPrice true i.val j.val ∧
      5 / 2 * scalarPrice false i.val j.val ≤ scalarPrice true i.val j.val ∧
      0 ≤ crossPrice true i.val j.val := by
    decide +kernel
  obtain ⟨hA, hB, hC⟩ := h ⟨o, by omega⟩ ⟨t, by omega⟩ ho hf
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hA
  · simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hB
  · exact_mod_cast hC

theorem checkerboard_unmeasured_black_total (o t : ℕ) (ho : 0 < o) (hf : o + t < 4)
    {M S C X Y : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (hc : C ^ 2 ≤ M * S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : M ≤ (matrixPrice false o t : ℝ) * X) (hs : S ≤ (scalarPrice false o t : ℝ) * Y) :
    M - 2 * C + S ≤ (matrixPrice true o t : ℝ) * X + (scalarPrice true o t : ℝ) * Y +
      (crossPrice true o t : ℝ) * Real.sqrt (X * Y) := by
  obtain ⟨hA, hB, hG⟩ := checkerboard_unmeasured_black_prices o t ho hf
  have hsq : (-(2 * C)) ^ 2 ≤ (2 / 3 * M + 3 / 2 * S) ^ 2 := by
    linarith only [hc, sq_nonneg (4 * M - 9 * S)]
  have hcs := le_of_sq_le_sq hsq (by positivity)
  have ha := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have hb := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 5 / 2)
  linarith only [hcs, ha, hb, mul_le_mul_of_nonneg_right hA hx, mul_le_mul_of_nonneg_right hB hy,
    mul_nonneg hG (Real.sqrt_nonneg (X * Y))]

/-- Remaining mixed estimates on the physical inputs. The signed estimate
is only needed for matching colors, outside the three-input black row. -/
def CheckerboardMixedMoments (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ := 2) : Prop :=
  let E := checkerboardLocalMean 6 c x hx H U B p
  let m := decide (x ∈ H)
  let o := (c.profile x).1
  let t := (c.profile x).2
  let X := checkerboardInputMean 6 c x hx H U B p true
  let Y := checkerboardScalarInput c black x hx H U B p
  E cbMatrix ≤ checkerboardMatrixRate m o t * X ∧
  E cbScalar ≤ checkerboardScalarRate m o t * Y ∧
  (m = black x → ¬(m = true ∧ o = 1 ∧ t = 0) →
    -(2 * E cbCross) ≤ 373 / (50 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t *
      Real.sqrt (X * Y))

theorem checkerboard_mixed_of_moments_rows {p : ℕ} (hdim : 1 < p) (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (hf : (c.freshNeighbors x).Nonempty) (H U B : Finset V)
    (hH : ∀ v ∈ H, black v = true) (hu : x ∈ U) (hb : x ∈ B)
    (h : CheckerboardMixedMoments c black x hx H U B p) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let X := checkerboardInputMean 6 c x hx H U B p true
    let Y := checkerboardScalarInput c black x hx H U B p
    checkerboardCutMean 6 c H U B p ≤
      (matrixPrice (black x) o t : ℝ) * X + (scalarPrice (black x) o t : ℝ) * Y +
        (crossPrice (black x) o t : ℝ) * Real.sqrt (X * Y) := by
  let _ : NeZero p := ⟨by omega⟩
  intro o t X Y
  let m := decide (x ∈ H)
  let E := checkerboardLocalMean 6 c x hx H U B p
  have ho : 0 < o := c.selectedEndpoints_profile_pos x hsel
  have ht : o + t < 4 := by
    have hsum := c.profile_fresh_sum x
    have hpos := Finset.card_pos.mpr hf
    dsimp only [o, t]
    omega
  obtain ⟨hm, hs, hc⟩ := h
  obtain ⟨he, hM, hS, hC⟩ := checkerboard_selected_squares (by decide : 4 ≤ 6) hdim
    c x hx hsel H U B hu hb
  have hX : 0 ≤ X := checkerboard_input_nonneg _ _ _ _ _ _ _
  have hY : 0 ≤ Y := checkerboard_scalar_input_nonneg _ _ _ _ _ _ _ p
  obtain ⟨hA, hB⟩ := checkerboard_rates_le m o t ho ht
  have hma := hm.trans (mul_le_mul_of_nonneg_right hA hX)
  have hsb := hs.trans (mul_le_mul_of_nonneg_right hB hY)
  rw [he]
  by_cases hmb : m = black x
  · rw [← hmb, sub_eq_add_neg, add_right_comm]
    refine add_le_add (add_le_add hma hsb) ?_
    refine checkerboard_cross_min m o t hM hS hC hX hY hma hsb fun hne ↦ (hc hmb hne).trans ?_
    unfold checkerboardSignedCoefficient
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) (Real.sqrt_nonneg _)
  have hmatch : m = true → black x = true := fun e ↦ hH x (of_decide_eq_true e)
  have hp : m = false ∧ black x = true := by
    revert hmb hmatch
    generalize m = u
    cases u <;> cases black x <;> decide
  rw [hp.1] at hma hsb
  rw [hp.2]
  exact checkerboard_unmeasured_black_total o t ho ht hM hS hC hX hY hma hsb

theorem checkerboard_mixed_of_moments (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (hf : (c.freshNeighbors x).Nonempty) (H U B : Finset V)
    (hH : ∀ v ∈ H, black v = true) (hu : x ∈ U) (hb : x ∈ B)
    (h : CheckerboardMixedMoments c black x hx H U B) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let X := checkerboardInputMean 6 c x hx H U B 2 true
    let Y := checkerboardScalarInput c black x hx H U B
    checkerboardCutMean 6 c H U B 2 ≤
      (matrixPrice (black x) o t : ℝ) * X + (scalarPrice (black x) o t : ℝ) * Y +
        (crossPrice (black x) o t : ℝ) * Real.sqrt (X * Y) := by
  exact checkerboard_mixed_of_moments_rows (by decide : 1 < 2) c black x hx hsel hdeg hf H U B hH hu hb h

/-- Remaining no-spectator bound, on the full local square and the
fresh marginal before expanding it into child cuts. -/
def CheckerboardCurvatureMoment (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ := 2) : Prop :=
  checkerboardLocalMean 6 c x hx H U B p cbTotal ≤
    (checkerboardCurvature (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
      checkerboardInputMean 6 c x hx H U B p false

theorem checkerboard_signed_of_curvature_rows {p : ℕ} (hdim : 1 < p) (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (hf : (c.freshNeighbors x).Nonempty) (hs : spectators c x = ∅) (H U B : Finset V)
    (hH : ∀ v ∈ H, black v = true) (hu : x ∈ U) (hb : x ∈ B)
    (h : CheckerboardCurvatureMoment c x hx H U B p) :
    checkerboardCutMean 6 c H U B p ≤
      (signedPrice (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardInputMean 6 c x hx H U B p true := by
  let _ : NeZero p := ⟨by omega⟩
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hsum := c.profile_fresh_sum x
    have hpos := Finset.card_pos.mpr hf
    omega
  have hle := (checkerboard_physical_prices (decide (x ∈ H)) (black x)
    (fun he ↦ hH x (of_decide_eq_true he)) _ _ (c.selectedEndpoints_profile_pos x hsel) ht).2.2.2
  rw [← checkerboard_local_mean_total hdim c x hx H U B hu hb,
    checkerboard_input_mean_no_spectators hdim c x hx hs]
  exact le_trans h (mul_le_mul_of_nonneg_right hle (checkerboard_input_nonneg _ _ _ _ _ _ _))

theorem checkerboard_signed_of_curvature (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (hf : (c.freshNeighbors x).Nonempty) (hs : spectators c x = ∅) (H U B : Finset V)
    (hH : ∀ v ∈ H, black v = true) (hu : x ∈ U) (hb : x ∈ B)
    (h : CheckerboardCurvatureMoment c x hx H U B) :
    checkerboardCutMean 6 c H U B 2 ≤
      (signedPrice (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardInputMean 6 c x hx H U B 2 true := by
  exact checkerboard_signed_of_curvature_rows (by decide : 1 < 2) c black x hx hsel hdeg hf hs
    H U B hH hu hb h

/-- When the spectator set is empty the mixed row cannot improve
the curvature row. Check the twelve legal non-detached profiles. -/
theorem checkerboard_empty_row_comparison (b : Bool) (o t : ℕ) (ho : 0 < o) (hf : o + t < 4) :
    (signedPrice b o t : ℝ) ≤ matrixPrice b o t + (scalarPrice b o t : ℝ) + crossPrice b o t := by
  have h : ∀ (m : Bool) (i j : Fin 4), 0 < i.val → i.val + j.val < 4 →
      signedPrice m i.val j.val ≤
        matrixPrice m i.val j.val + scalarPrice m i.val j.val + crossPrice m i.val j.val := by
    decide +kernel
  exact_mod_cast h b ⟨o, by omega⟩ ⟨t, by omega⟩ ho hf

/-- Analytic hypotheses only on the cuts in the induction. The history H
and the common region B are frozen, and no descendant mean is assumed. -/
def CheckerboardFreshMoments (G : SimpleGraph V) [DecidableRel G.Adj]
    (black : V → Bool) (H B : Finset V) (p : ℕ := 2) : Prop :=
  ∀ (c : Cut G) (x : V) (hsel : x ∈ c.selectedEndpoints),
    x ∈ B → c.freshNeighbors x ⊆ B → (∀ e ∈ c.selected, e.1 ∈ B) →
    (c.freshNeighbors x).Nonempty →
    let hx := c.root_not_removed x (c.selectedEndpoints_profile_pos x hsel)
    (spectators c x ≠ ∅ → CheckerboardMixedMoments c black x hx H Finset.univ B p) ∧
      (spectators c x = ∅ → CheckerboardCurvatureMoment c x hx H Finset.univ B p)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem checkerboard_torus_mixed_rows {p : ℕ} (hdim : 1 < p) (black : TV → Bool) (H B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (h : CheckerboardFreshMoments (TG) black H B p)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hf : (c.freshNeighbors x).Nonempty) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B p
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .mixed
      (fun J ↦ raw (c.child x J.val true)) (fun J ↦ raw (c.child x J.val false)) := by
  let _ : NeZero p := ⟨by omega⟩
  intro raw
  have hx := c.root_not_removed x (c.selectedEndpoints_profile_pos x hsel)
  let X := checkerboardInputMean 6 c x hx H Finset.univ B p true
  let Y := checkerboardScalarInput c black x hx H Finset.univ B p
  let o := (c.profile x).1
  let t := (c.profile x).2
  have he : raw c ≤ (matrixPrice (black x) o t : ℝ) * X + (scalarPrice (black x) o t : ℝ) * Y +
      (crossPrice (black x) o t : ℝ) * Real.sqrt (X * Y) := by
    by_cases hs : spectators c x = ∅
    · have hy : Y = X := by
        unfold Y X checkerboardScalarInput
        rw [hs, Finset.prod_empty, one_mul, checkerboard_input_mean_no_spectators hdim c x hx hs]
      have hn : 0 ≤ X := checkerboard_input_nonneg _ _ _ _ _ _ _
      have ht : o + t < 4 := by
        have hsum := c.profile_fresh_sum x
        rw [torus_degree_four] at hsum
        have hpos := Finset.card_pos.mpr hf
        dsimp only [o, t]
        omega
      have hle := checkerboard_empty_row_comparison (black x) o t (c.selectedEndpoints_profile_pos _ hsel) ht
      rw [hy, Real.sqrt_mul_self hn, ← add_mul, ← add_mul]
      exact (checkerboard_signed_of_curvature_rows hdim c black x hx hsel (torus_degree_four x) hf hs
        H Finset.univ B hH (Finset.mem_univ _) hb ((h c x hsel hb hsub hall hf).2 hs)).trans
          (mul_le_mul_of_nonneg_right hle hn)
    · exact checkerboard_mixed_of_moments_rows hdim c black x hx hsel (torus_degree_four x) hf
        H Finset.univ B hH (Finset.mem_univ _) hb ((h c x hsel hb hsub hall hf).1 hs)
  unfold X Y at he
  dsimp only [checkerboardScalarInput] at he
  rw [checkerboard_input_six_rows hdim, checkerboard_input_six_rows hdim] at he
  unfold discountedDeletionCharge
  rw [mul_div_cancel₀ _ (by norm_num : (99999 / 100000 : ℝ) ≠ 0)]
  exact he

theorem checkerboard_torus_signed_rows {p : ℕ} (hdim : 1 < p) (black : TV → Bool) (H B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (h : CheckerboardFreshMoments (TG) black H B p)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hf : (c.freshNeighbors x).Nonempty) (hs : spectators c x = ∅) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B p
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .signed
      (fun J ↦ raw (c.child x J.val true)) (fun J ↦ raw (c.child x J.val false)) := by
  let _ : NeZero p := ⟨by omega⟩
  intro raw
  have hx := c.root_not_removed x (c.selectedEndpoints_profile_pos x hsel)
  have he := checkerboard_signed_of_curvature_rows hdim c black x hx hsel (torus_degree_four x) hf hs
    H Finset.univ B hH (Finset.mem_univ _) hb ((h c x hsel hb hsub hall hf).2 hs)
  rw [checkerboard_input_six_rows hdim] at he
  unfold discountedDeletionCharge
  rw [mul_div_cancel₀ _ (by norm_num : (99999 / 100000 : ℝ) ≠ 0)]
  exact he

theorem checkerboard_torus_mixed (black : TV → Bool) (H B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (h : CheckerboardFreshMoments (TG) black H B)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hf : (c.freshNeighbors x).Nonempty) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B 2
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .mixed
      (fun J ↦ raw (c.child x J.val true)) (fun J ↦ raw (c.child x J.val false)) := by
  exact checkerboard_torus_mixed_rows (by decide : 1 < 2) black H B hH h c x hsel hb hsub hall hf

theorem checkerboard_torus_signed (black : TV → Bool) (H B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (h : CheckerboardFreshMoments (TG) black H B)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hf : (c.freshNeighbors x).Nonempty) (hs : spectators c x = ∅) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B 2
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .signed
      (fun J ↦ raw (c.child x J.val true)) (fun J ↦ raw (c.child x J.val false)) := by
  exact checkerboard_torus_signed_rows (by decide : 1 < 2) black H B hH h c x hsel hb hsub hall hf hs

end PEPSProofs.ReadoutBorn

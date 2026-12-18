import PEPSProofs.CheckerboardGenerationCharge
import PEPSProofs.CheckerboardStarActualStep
import PEPSProofs.CheckerboardRootMargin
import PEPSProofs.CheckerboardDetachedStep

/-! Keep one common distance and discount for every actual white-generation branch. -/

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

def cbGenerationUpdate (f : Cut G → ℝ) : ℝ :=
  if c.freshNeighbors x = ∅ then
    (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) * f (c.fullDeletion x)
  else cbGenerationStep c black x f

theorem cbGeneration_update_nonneg (hsel : x ∈ c.selectedEndpoints) (hdeg : G.degree x = 4)
    (f : Cut G → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ cbGenerationUpdate c black x f := by
  have ho := c.selectedEndpoints_profile_pos x hsel
  have hs := c.profile_fresh_sum x
  unfold cbGenerationUpdate
  split
  next he =>
    have ht := Finset.card_eq_zero.mpr he
    have hd : ∀ (b : Bool) (o t : Fin 5), 0 < o.val → o.val + t.val = 4 →
        0 ≤ detached b o.val t.val := by decide +kernel
    apply mul_nonneg _ (hf _)
    exact_mod_cast hd (black x) ⟨(c.profile x).1, by omega⟩ ⟨(c.profile x).2, by omega⟩ ho (by dsimp; omega)
  next he =>
    have ht := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    exact cbGeneration_step_nonneg c black x f hf ho (by omega)

theorem cbGeneration_update_scale {r : ℝ} (hr : 0 ≤ r) {f g : Cut G → ℝ}
    (he : ∀ (J : Inputs c x) (k : Bool), g (c.child x J.val k) = r * f (c.child x J.val k)) :
    cbGenerationUpdate c black x g = r * cbGenerationUpdate c black x f := by
  unfold cbGenerationUpdate
  split
  · have hh : g (c.fullDeletion x) = r * f (c.fullDeletion x) :=
      he ⟨c.freshNeighbors x, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩ true
    rw [hh, mul_left_comm]
  · rw [← cbGeneration_scale c black x f r hr]
    exact cbGeneration_congr c black x he

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem cbGeneration_raw_update {p : ℕ} (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset TV)
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints)
    {k : ℕ} (hm : c.FrontierWithin B (k + 1)) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B p
    raw c ≤ cbGenerationUpdate c (checkerboardSevenBlack hEven phase) x raw := by
  intro raw
  have ho := c.selectedEndpoints_profile_pos x hsel
  have hb := hm.root_mem ho
  unfold cbGenerationUpdate
  split
  next hf => exact checkerboard_detached_step_rows hp c _ x hsel hf H hH B hb
  next hf =>
    refine cbGeneration_torus hp hEven phase H B hH c x hsel hb (hm.fresh_subset ho) ?_
      (Finset.nonempty_iff_ne_empty.mpr hf)
    exact fun e he ↦ (Cut.frontierWithin_iff c B (k + 1)).mp hm e he e.1 (by simp)

/-- Only these properties of a cut error are needed by the finite continuation trees. -/
structure CBArmData (L : ℕ) [NeZero L] [Fact (1 < L)] where
  raw : Cut (torusGraph L L) → ℝ
  nonneg : ∀ c, 0 ≤ raw c
  empty : ∀ c, c.selected = ∅ → raw c = 0

def CBArmData.HasUpdate (R : CBArmData L) (B : Finset TV) (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)) (x : TV), x ∈ c.selectedEndpoints → ∀ {k : ℕ}, c.FrontierWithin B (k + 1) →
    R.raw c ≤ cbGenerationUpdate c black x R.raw

def cbArmBorn (p : ℕ) (hp : 2 ≤ p) (H B : Finset TV) : CBArmData L where
  raw a := checkerboardCutMean 6 a H Finset.univ B p
  nonneg _ := by
    let _ : NeZero p := ⟨by omega⟩
    exact checkerboardCutMean_nonneg _ _ _ _
  empty c hc := by
    let _ : NeZero p := ⟨by omega⟩
    exact checkerboardCutMean_empty (by decide : 6 ≠ 0) c H Finset.univ B hc

theorem cbArmBorn_update {p : ℕ} (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H B : Finset TV) (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true) :
    (cbArmBorn p hp H B).HasUpdate B (checkerboardSevenBlack hEven phase) := by
  intro c x hx k hm
  exact cbGeneration_raw_update hp hEven phase H B hH c x hx hm

/-- One deletion, with exactly one distance unit and one factor of ρ spent.
The two budgets can differ, so a branch with fewer than three arms may stop early. -/
theorem cbGeneration_margin (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV)
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase))
    (c : Cut (TG)) (x : TV) (hsel : x ∈ c.selectedEndpoints) (k n : ℕ) :
    let ρ := (99999 / 100000 : ℝ)
    let raw := R.raw
    let error := checkerboardMarginNormalizedError B 512 raw
    ρ ^ (n + 1) * error (k + 1) c ≤
      cbGenerationUpdate c (checkerboardSevenBlack hEven phase) x (fun a ↦ ρ ^ n * error k a) := by
  intro ρ raw error
  have hp : 0 < ρ := by norm_num [ρ]
  by_cases hm : c.FrontierWithin B (k + 1)
  · let r := ρ ^ n / (512 * ρ ^ k)
    have hr : 0 ≤ r := by unfold r; positivity
    have he (J : Inputs c x) (b : Bool) :
        ρ ^ n * error k (c.child x J.val b) = r * raw (c.child x J.val b) := by
      have hh : (c.child x J.val b).FrontierWithin B k :=
        hm.eraseRoot (c.selectedEndpoints_profile_pos x hsel)
          (J.val ∩ c.freshNeighbors x) Finset.inter_subset_right b
      unfold error
      rw [checkerboardMarginNormalizedError_of_margin _ _ _ _ _ hh]
      unfold r ρ
      ring
    rw [cbGeneration_update_scale c _ x hr he]
    have hpar : ρ ^ (n + 1) * error (k + 1) c = r * raw c := by
      unfold error
      rw [checkerboardMarginNormalizedError_of_margin _ _ _ _ _ hm]
      change ρ ^ (n + 1) * (raw c / (512 * ρ ^ (k + 1))) = _
      unfold r
      rw [pow_succ, pow_succ]
      field_simp
    rw [hpar]
    exact mul_le_mul_of_nonneg_left (hR c x hsel hm) hr
  · have he : error (k + 1) c = 0 := by
      simp only [error, checkerboardMarginNormalizedError, ite_eq_right hm]
    rw [he, mul_zero]
    exact cbGeneration_update_nonneg c _ x hsel (torus_degree_four x) _ fun a ↦
      mul_nonneg (pow_nonneg hp.le _) (checkerboardMarginNormalizedError_nonneg B 512
        (by norm_num) raw k a (R.nonneg _))

end PEPSProofs.ReadoutBorn

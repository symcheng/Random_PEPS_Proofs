import PEPSProofs.CheckerboardEightWindowLaw
import PEPSProofs.CheckerboardEightShapeTail

/-! From a bound on each colored word to the deterministic torus inequality.
Subtract the strip potential at the left anchor and add it at the shifted anchor. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def score (P : Fin 2 → ℕ → ℤ) (c : Fin 2) (w : ReadoutEightWindow) : ℝ :=
  localSpin c w + localCore c w - localLaw c w - localArea w - localEuler w +
    (orbit (difference P c) w : ℝ) / 160000000

def LocalBound (P : Fin 2 → ℕ → ℤ) : Prop :=
  ∀ (c : Fin 2) (w : ReadoutEightWindow), readoutEightWindowValid w = true →
    score P c w ≤ 1 / 1000000

theorem score_sum (P : Fin 2 → ℕ → ℤ) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    (∑ x, score P (color he phase x) (readoutEightTorusWord S x)) =
      shapeLog he phase S - lawLog he phase S -
        (∑ x, localArea (readoutEightTorusWord S x)) - eulerCharge S := by
  simp only [score, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_localSpin, sum_localCore, sum_localLaw, sum_localEuler, shapeLog]
  rw [← Int.cast_sum, total_difference, Int.cast_zero, zero_div, add_zero]

theorem free_orbit (f : ReadoutEightWindow → ℤ) (h : f (fun _ ↦ 2) = 0) :
    orbit f (fun _ ↦ 2) = 0 := by
  rw [orbit_eq]
  exact Finset.sum_eq_zero fun _ _ ↦ h

theorem free_score (P : Fin 2 → ℕ → ℤ) (hp : ∀ c, P c 728 = 0) (c : Fin 2) :
    score P c (fun _ ↦ 2) = 0 := by
  let w : ReadoutEightWindow := fun _ ↦ 2
  have hd : difference P c w = 0 := by
    have hz : readoutEightWordValue (fun _ : Fin 6 ↦ 2) = 728 := by decide
    change P (1 - c) (readoutEightWordValue (fun _ : Fin 6 ↦ 2)) -
      P c (readoutEightWordValue (fun _ : Fin 6 ↦ 2)) = 0
    rw [hz, hp, hp, sub_zero]
  have hs : orbit (difference P c) w = 0 := free_orbit _ hd
  have ht : turn w = 0 := free_orbit _ (by decide)
  have he : outside w = 0 := free_orbit _ (by decide)
  have hn : readoutEightWindowOccupied w = 0 := rfl
  have ho : readoutEightWindowOuter w = 0 := rfl
  have hb : readoutEightWindowBoundary w = 0 := by unfold w; decide
  have hh : readoutEightWindowHoleFour w = 0 := by unfold w; decide
  have hi : inside w = 0 := rfl
  have hl : tip w = 0 := by unfold w; decide
  change score P c w = 0
  simp [score, localSpin, localCore, localEdges, localLaw, localSite, localPolygon, localEuler,
    localArea, hs, ht, he, hn, ho, hb, hh, hi, hl]

omit [Fact (2 < L)] in
theorem active_sum {P : Fin 2 → ℕ → ℤ} (hp : ∀ c, P c 728 = 0) (h : LocalBound P)
    (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected)
    (hn : 2 ≤ S.card) :
    (∑ x, score P (color he phase x) (readoutEightTorusWord S x)) ≤
      S.card * (25 / 1000000 : ℝ) := by
  have hs : ∑ x ∈ readoutEightActiveWindows S, score P (color he phase x) (readoutEightTorusWord S x) =
      ∑ x, score P (color he phase x) (readoutEightTorusWord S x) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [readoutEight_torusWord_eq_free_of_not_active S x hx, free_score P hp]
  rw [← hs]
  refine (Finset.sum_le_sum fun x _ ↦ h _ _ (readoutEight_torusWord_valid S hS hn x)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((readoutEightActiveWindows S).card : ℝ) ≤ 25 * (S.card : ℝ) := by
    exact_mod_cast card_readoutEightActiveWindows_le S
  linarith only [hc]

theorem window_of_local {P : Fin 2 → ℕ → ℤ} (hp : ∀ c, P c 728 = 0) (h : LocalBound P) :
    WindowBound := by
  intro k _ _ _ he phase S hS hn
  have hw := active_sum hp h he phase S hS hn
  rw [score_sum] at hw
  linarith only [hw, area_bound S]

end PEPSProofs.ReadoutBorn.CheckerboardEight

import PEPSProofs.CheckerboardSevenBondMargin

/-! From inverse moments on an actual Gaussian cut to one deterministic
function of the support. Neither endpoint is assumed independent of the other. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Analytic input still needed from the original Gaussian law. K pays for
the seed only. Both bounds use the same route and share its product budget. -/
def RoutedCuts (K : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] [Fact (1 < l)] [Fact (2 < l)]
    (he : 2 ∣ l) (phase : ZMod 2) (r : ℕ), checkerboardUseBall l r →
    ∀ (P : Finset (TorusVertex l l)) (y : P → Fin 2) (v : TorusVertex l l),
    (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true} →
    checkerboardSevenBlack he phase v = true → v ∉ P →
    let B := torusPrefixBall v r
    ∀ S ∈ exteriorRootComponents (torusGraph l l) B v,
    ∀ x ∈ S, x ∉ B → ∀ a ∈ checkerboardSevenSelectedFaces S,
    x ∈ checkerboardSevenFaceSites a → ∀ A Z,
    Route (checkerboardSevenBlack he phase) (checkerboardSevenFaceSites a)
      (checkerboardSevenFaceHalo S) 0 A Z →
    ∃ u w : ℝ≥0∞, u * w ≤ A * Z ∧
    ReadoutCutRatioMoment (G := torusGraph l l) (D := 7) (checkerboardSevenFaceHalo S)
      0 (history P y) B (B ∩ exterior S) (8 / 3) (ENNReal.ofReal (Real.exp K) * u) ∧
    ReadoutCutRatioMoment (G := torusGraph l l) (D := 7) (checkerboardSevenFaceHalo S)
      0 (fun _ ↦ none) Finset.univ (exterior S) (8 / 3) (ENNReal.ofReal (Real.exp K) * w)

theorem holder_route (K : ℝ) (he : 2 ∣ L) (phase : ZMod 2)
    {v a : TV} {S : Finset TV} (hv : v ∈ S) (hb : checkerboardSevenBlack he phase v = true)
    {A Z : ℝ≥0∞} (hr : Route (checkerboardSevenBlack he phase) (checkerboardSevenFaceSites a)
      (checkerboardSevenFaceHalo S) 0 A Z) :
    holderBound (ENNReal.ofReal (torusPrice S v (whiteSite he phase)))
      (ENNReal.ofReal (Real.exp K) * A) (ENNReal.ofReal (Real.exp K) * Z) ≤
    ENNReal.ofReal (shapePrice K he phase S) := by
  have hc : whiteSite he phase v = false := by simp [whiteSite, hb]
  have hp := torusPrice_quarter S v _ hv hc
  rw [holderBound, ENNReal.ofReal_rpow_of_nonneg (torusPrice_pos S v _).le (by norm_num)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) (routed_bound _ _ _ hr K)).trans ?_
  have hs := zero_le_one.trans spinSeam_one
  rw [← ENNReal.ofReal_mul (by unfold rootPrice; positivity), shapePrice,
    mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, shapeLog]
  exact le_of_eq (by congr 3; ring)

theorem holder_product {a z A Z : ℝ≥0∞} (h : a * z ≤ A * Z) (M t : ℝ≥0∞) :
    holderBound M (t * a) (t * z) ≤ holderBound M (t * A) (t * Z) := by
  have hn : (0 : ℝ) ≤ 3 / 8 := by norm_num
  unfold holderBound
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hn, ← ENNReal.mul_rpow_of_nonneg _ _ hn,
    mul_mul_mul_comm t a t z, mul_mul_mul_comm t A t Z]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h) hn)

theorem cut_estimate {K : ℝ} (hc : RoutedCuts K) (he : 2 ∣ L) (phase : ZMod 2)
    {r : ℕ} (hr : checkerboardUseBall L r) (P : Finset TV) (y : P → Fin 2) (v : TV)
    (hp : (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true})
    (hb : checkerboardSevenBlack he phase v = true) (hn : v ∉ P)
    (S : Finset TV) (hs : S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v) :
    let B := torusPrefixBall v r
    ∃ A Z, ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
        0 (history P y) B (B ∩ exterior S) (8 / 3) A ∧
      ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
        0 (fun _ ↦ none) Finset.univ (exterior S) (8 / 3) Z ∧
      holderBound (ENNReal.ofReal (torusPrice S v (whiteSite he phase))) A Z ≤
        ENNReal.ofReal (shapePrice K he phase S) := by
  have hv : v ∈ torusPrefixBall v r := by simp [torusPrefixBall]
  obtain ⟨x, hx, ho, a, ha, hxa, A, Z, hR⟩ := exterior_route he phase hv hs
  obtain ⟨u, w, huw, hA, hZ⟩ := hc L he phase r hr P y v hp hb hn S hs x hx ho a ha hxa A Z hR
  exact ⟨_, _, hA, hZ, (holder_product huw _ _).trans (holder_route K he phase
    ((mem_exteriorRootComponents Γ _ v S).mp hs).1 hb hR)⟩

theorem momentTail_of_sum {K : ℝ} (hc : RoutedCuts K) (he : 2 ∣ L) (phase : ZMod 2)
    {r : ℕ} (hr : checkerboardUseBall L r) (P : Finset TV) (y : P → Fin 2) (v : TV)
    (hp : (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true})
    (hb : checkerboardSevenBlack he phase v = true) (hn : v ∉ P)
    {R : ℝ} (ht : (∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v,
      shapePrice K he phase S) ≤ 2 * R) :
    MomentTail he phase (history P y) (torusPrefixBall v r) v R := by
  have h := cut_estimate hc he phase hr P y v hp hb hn
  dsimp only at h
  choose! A Z hAZ using h
  refine ⟨A, Z, fun S hs ↦ ⟨(hAZ S hs).1, (hAZ S hs).2.1⟩, ?_⟩
  refine (Finset.sum_le_sum fun S hs ↦ (hAZ S hs).2.2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ (shape_pos K he phase S).le)]
  exact ENNReal.ofReal_le_ofReal ht

end PEPSProofs.ReadoutBorn.CheckerboardSeven

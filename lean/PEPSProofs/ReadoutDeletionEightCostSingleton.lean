import PEPSProofs.ReadoutDeletionEightDimerInactive

/-! Traced singleton costs with active sites masked by the approximation
ball. The costs use the same earlier-closed labels in both contractions. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

theorem ReadoutCutRatioMoment.mono_cost {C U T : Finset V} {q : ℝ} {h : V → Option (Fin 2)}
    {p : ℝ} {K K' : ℝ≥0∞}
    (hK : ReadoutCutRatioMoment (G := G) (D := D) C q h U T p K) (hle : K ≤ K') :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U T p K' := by
  exact hK.mono fun _ h ↦ h.trans hle

/-- Closed legs are witnessed by the original opposite graph endpoints. -/
def ReadoutEightClosedLegs (G : SimpleGraph V) (v : V) (R : Finset V)
    (S : Finset (IncidentEdge G v)) : Prop :=
  ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∈ R ∧ ∃ f : IncidentEdge G w, e.val = f.val

omit [Fintype V] [DecidableRel G.Adj] in
theorem readoutEightClosedLegs_adj (R : Finset V) {v w : V} (hw : w ∈ R) (hvw : G.Adj v w) :
    ∃ S : Finset (IncidentEdge G v), S.card = 1 ∧ ReadoutEightClosedLegs G v R S := by
  let b := ManyBody.Edge.ofAdj hvw
  have hL : b.val.1 = v ∨ b.val.2 = v :=
    (ManyBody.Edge.ofAdj_endpoints hvw).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  have hR : b.val.1 = w ∨ b.val.2 = w :=
    (ManyBody.Edge.ofAdj_endpoints hvw).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)
  refine ⟨{⟨b, hL⟩}, Finset.card_singleton _, ?_⟩
  intro e he
  rcases Finset.mem_singleton.mp he with rfl
  exact ⟨w, G.ne_of_adj hvw, hw, ⟨⟨b, hR⟩, rfl⟩⟩

/-- The interpolation of the second and third inverse Gamma moments at
the exponent used by the core. -/
def readoutEightCoreGamma (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (readoutGammaSecond p) ^ (1 / 3 : ℝ) *
    ENNReal.ofReal (readoutGammaThird p) ^ (2 / 3 : ℝ)

theorem readoutEightCoreGamma_decreasing {p p' : ℝ} (hp : 3 < p) (h : p ≤ p') :
    readoutEightCoreGamma p' ≤ readoutEightCoreGamma p := by
  unfold readoutEightCoreGamma
  gcongr
  · exact readoutGammaSecond_decreasing (by linarith) h
  · exact readoutGammaThird_decreasing hp h

theorem readoutEightCoreGamma_twelve_finite : readoutEightCoreGamma 12 < ∞ := by
  unfold readoutEightCoreGamma
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

theorem readoutEightSingleton_shape_twelve {k : ℕ} (hD : 6 ≤ D) (hk : 1 ≤ k) :
    12 ≤ 2 * D ^ k := by
  have h := Nat.pow_le_pow_right (by omega : 0 < D) hk
  rw [pow_one] at h
  omega

/-- The core charge of a startup singleton before applying Hölder. -/
def readoutEightStartupSingletonMoment : ℝ≥0∞ := max 1 (readoutEightCoreGamma 12)

theorem readoutEightStartupSingletonMoment_finite : readoutEightStartupSingletonMoment < ∞ :=
  max_lt ENNReal.one_lt_top readoutEightCoreGamma_twelve_finite

def readoutEightSingletonTariff (i : ℕ) : ℝ :=
  (5273 / 5000) / (41 / 40) ^ (i - 2)

theorem readoutEightSingletonTariff_one_le {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) :
    1 ≤ readoutEightSingletonTariff k := by
  interval_cases k <;> norm_num [readoutEightSingletonTariff]

private theorem singleton_moments_all_masks {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hTr : h v = none)
    (R : Finset V) (hRU : Disjoint R U) (S : Finset (IncidentEdge G v))
    (hS : ReadoutEightClosedLegs G v R S) (hd : 3 < 2 * D ^ S.card) :
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h U (U \ {v}) 2
      (max 1 (ENNReal.ofReal (readoutGammaSecond (2 * D ^ S.card : ℕ)))) ∧
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h U (U \ {v}) (8 / 3)
      (max 1 (readoutEightCoreGamma (2 * D ^ S.card : ℕ))) := by
  by_cases hv : v ∈ U
  · let T := U \ {v}
    have hSet : insert v T = U := by
      ext w
      by_cases hw : w = v <;> simp [T, hw, hv]
    have hNot : v ∉ T := by simp [T]
    have hS' (e : IncidentEdge G v) (he : e ∈ S) :
        ∃ w, v ≠ w ∧ w ∉ T ∧ ∃ f : IncidentEdge G w, e.val = f.val := by
      obtain ⟨w, hw, hwR, f, hf⟩ := hS e he
      exact ⟨w, hw, fun hwT ↦ Finset.disjoint_left.mp hRU hwR (Finset.mem_sdiff.mp hwT).1, f, hf⟩
    have hB := readoutCut_traced_singleton_moments hq hq₁ hD h T v hNot hTr S hd hS'
    rw [hSet] at hB
    exact ⟨hB.1.mono_cost (le_max_right _ _), hB.2.mono_cost (le_max_right _ _)⟩
  · have hD' : Disjoint U ({v} : Finset V) := by simpa using hv
    exact ⟨(readoutCut_inactive_block_moment {v} U hD' q h (by norm_num : (0 : ℝ) ≤ 2)).mono_cost
      (le_max_left _ _),
      (readoutCut_inactive_block_moment {v} U hD' q h (by norm_num : (0 : ℝ) ≤ 8 / 3)).mono_cost
        (le_max_left _ _)⟩

/-- A single closed neighbor already gives the uniform startup cost. -/
theorem readoutCut_traced_startup_singleton_moment (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (hTr : h v = none) (R : Finset V) (hRU : Disjoint R U)
    (S : Finset (IncidentEdge G v)) (hS : ReadoutEightClosedLegs G v R S) (hCard : 1 ≤ S.card) :
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h U (U \ {v}) (8 / 3)
      readoutEightStartupSingletonMoment := by
  have hNat : 12 ≤ 2 * D ^ S.card := readoutEightSingleton_shape_twelve hD hCard
  have hReal : (12 : ℝ) ≤ (2 * D ^ S.card : ℕ) := by exact_mod_cast hNat
  apply (singleton_moments_all_masks hq hq₁ (by omega : D ≠ 0) h U v hTr R hRU S hS (by omega)).2.mono_cost
  exact max_le_max le_rfl (readoutEightCoreGamma_decreasing (by norm_num) hReal)

/-- Ordinary core singletons retain their count-dependent tariff even
when the site itself is inactive in the approximation ball. -/
theorem readoutCut_traced_ordinary_singleton_moment (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (hTr : h v = none) (R : Finset V) (hRU : Disjoint R U)
    (S : Finset (IncidentEdge G v)) (hS : ReadoutEightClosedLegs G v R S)
    (hi : 2 ≤ S.card) (hi' : S.card ≤ 4) :
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h U (U \ {v}) (8 / 3)
      (ENNReal.ofReal (readoutEightSingletonTariff S.card) ^ (4 / 3 : ℝ)) := by
  have hNat := readoutEightSingleton_shape_twelve hD (by omega : 1 ≤ S.card)
  have hK := (singleton_moments_all_masks hq hq₁ (by omega : D ≠ 0) h U v hTr R hRU S hS (by omega)).2
  have hR : (6 : ℝ) ≤ D := by exact_mod_cast hD
  have hTariff := readoutNearHalf_singleton_tariff hR S.card hi hi'
  have hRpow : (readoutEightCoreGamma (2 * D ^ S.card : ℕ)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (readoutEightSingletonTariff S.card) := by
    simpa only [readoutEightCoreGamma, readoutEightSingletonTariff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using hTariff
  have hBound := ENNReal.rpow_le_rpow hRpow (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rw [← ENNReal.rpow_mul, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, ENNReal.rpow_one] at hBound
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (readoutEightSingletonTariff S.card) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (readoutEightSingletonTariff_one_le hi hi')
  have hF := ENNReal.rpow_le_rpow hOne (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rw [ENNReal.one_rpow] at hF
  exact hK.mono_cost (max_le hF hBound)

/-- The rate-two leaf cost from one closed leg. -/
theorem readoutCut_traced_leaf_moment (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (hTr : h v = none) (R : Finset V) (hRU : Disjoint R U)
    (S : Finset (IncidentEdge G v)) (hS : ReadoutEightClosedLegs G v R S) (hCard : S.card = 1) :
    ReadoutCutRatioMoment (G := G) (D := D) {v} q h U (U \ {v}) 2 (ENNReal.ofReal (131 / 100 : ℝ)) := by
  have hNat := readoutEightSingleton_shape_twelve hD (by omega : 1 ≤ S.card)
  have hB := (singleton_moments_all_masks hq hq₁ (by omega : D ≠ 0) h U v hTr R hRU S hS (by omega)).1
  refine hB.mono_cost (max_le ?_ ?_)
  · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 131 / 100)
  · rw [hCard, pow_one, Nat.cast_mul, Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal (readoutNearHalf_leaf_tariff (by exact_mod_cast hD))

end PEPSProofs.ReadoutBorn

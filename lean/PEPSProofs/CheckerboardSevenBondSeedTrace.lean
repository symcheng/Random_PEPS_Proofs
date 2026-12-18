import PEPSProofs.CheckerboardSevenBondSeedBall

/-! The traced seed uses one adjacent pair, then two singletons.
The empty history removes all noise dependence. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

def seedTariff : ℝ≥0∞ :=
  readoutEightStartupDimerMoment ^ (3 / 4 : ℝ) *
    (readoutEightStartupSingletonMoment ^ (3 / 4 : ℝ)) ^ (2 : ℕ)

theorem seedTariff_finite : seedTariff < ∞ := by
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) readoutEightStartupDimerMoment_finite.ne)
    (ENNReal.pow_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      readoutEightStartupSingletonMoment_finite.ne))

theorem seed_tariff_bound (P : ReadoutEightPlaquette G) (o : ReadoutEightCoreOrder G ∅ P.sites)
    (hp : o.tally.seedPairs = 1) (hs : o.tally.startupSingles = 2) :
    o.tariff ≤ seedTariff := by
  have hn : P.sites.card ≤ 4 := Finset.card_le_four
  have h := o.tally_sites
  rw [ReadoutEightCoreTally.startupSites, hp, hs] at h
  have hz : o.tally.ordinarySites = 0 := by omega
  have ht := o.tariff_balance
  rw [ReadoutEightCoreTally.startupFactor, hp, hs, hz, pow_one, pow_zero, mul_zero,
    pow_zero, mul_one, mul_one] at ht
  exact (le_mul_of_one_le_right zero_le
    (one_le_pow₀ (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 41 / 40)))).trans_eq ht

theorem trace_ratio_noise (U T : Finset V) (q : ℝ) :
    deletionForwardRatio (G := G) (D := 7) q (fun _ ↦ none) U T =
      deletionForwardRatio (G := G) (D := 7) 0 (fun _ ↦ none) U T := by
  funext z
  simp only [deletionForwardRatio, deletionContraction, contraction_empty_history]

theorem seed_trace_moment (P : ReadoutEightPlaquette G) :
    ReadoutCutRatioMoment (G := G) (D := 7) P.sites 0 (fun _ ↦ none) Finset.univ
      (Finset.univ \ P.sites) (8 / 3) (seedTariff ^ (4 / 3 : ℝ)) := by
  obtain ⟨o, _, hp, hs⟩ := P.seed
  have h := o.moment (by decide : 6 ≤ 7) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun _ ↦ none) Finset.univ (by simp) (fun _ _ ↦ rfl)
  have hb := h.mono_cost (ENNReal.rpow_le_rpow (seed_tariff_bound P o hp hs) (by norm_num))
  unfold ReadoutCutRatioMoment at hb
  rw [trace_ratio_noise] at hb
  exact hb

def seedBudget : ℝ≥0∞ := 1 + contactCost ^ 3 + seedTariff ^ (4 / 3 : ℝ)

def seedLog : ℝ := Real.log seedBudget.toReal

theorem seedBudget_finite : seedBudget < ∞ := by
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩,
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) seedTariff_finite.ne⟩

theorem seedLog_eq : ENNReal.ofReal (Real.exp seedLog) = seedBudget := by
  have h : 1 ≤ seedBudget := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le h).ne' seedBudget_finite.ne
  rw [seedLog, Real.exp_log hp, ENNReal.ofReal_toReal seedBudget_finite.ne]

def CutPair (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (y : H → Fin 2)
    (B C : Finset V) (A Z : ℝ≥0∞) : Prop :=
  ReadoutCutRatioMoment (G := G) (D := 7) C 0 (history H y)
    B (B ∩ (Finset.univ \ C)) (8 / 3) A ∧
  ReadoutCutRatioMoment (G := G) (D := 7) C 0 (fun _ ↦ none)
    Finset.univ (Finset.univ \ C) (8 / 3) Z

theorem seed_square (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (P : ReadoutEightPlaquette G) (hB : P.a ∉ B) :
    CutPair G H y B P.sites (ENNReal.ofReal (Real.exp seedLog)) (ENNReal.ofReal (Real.exp seedLog)) := by
  rw [seedLog_eq]
  exact ⟨(seed_ball_moment H y B P hB).mono_cost (le_add_right le_rfl),
    (seed_trace_moment P).mono_cost (le_add_left le_rfl)⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven

import PEPSProofs.ReadoutDeletionEightCostSingleton
import PEPSProofs.ReadoutDeletionEightDimerDimensionSeed

/-! Uniform fully traced charge of the initial square's adjacent seed,
including the masks of the approximation ball. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Per-denominator charge for the initial dimer before applying Hölder. -/
def readoutEightStartupDimerMoment : ℝ≥0∞ :=
  max readoutEightStartupSingletonMoment (readoutDimerSeedBound 6 (8 / 3))

theorem readoutEightStartupDimerMoment_finite : readoutEightStartupDimerMoment < ∞ :=
  max_lt readoutEightStartupSingletonMoment_finite
    (readoutDimerSeedBound_finite (by decide) (by norm_num) (by norm_num))

private theorem readoutCut_traced_seed_one_active (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    {v w : V} (hAdj : G.Adj v w) (hA : v ∈ U) (hI : w ∉ U) (hTr : h v = none) :
    ReadoutCutRatioMoment (G := G) (D := D) {v, w} q h U (U \ {v, w}) (8 / 3)
      readoutEightStartupDimerMoment := by
  let T : Finset V := U \ {v, w}
  have hv : v ∉ T := by simp [T]
  have hw : w ∉ T := by simp [T]
  have hSet : insert v T = U := by
    ext z
    by_cases hz : z = v
    · simp [hz, hA]
    by_cases hz' : z = w
    · simp [hz', T, hI, Ne.symm (G.ne_of_adj hAdj)]
    · simp [hz, hz', T]
  obtain ⟨S, hCard, hS⟩ := readoutEightClosedLegs_adj {w} (Finset.mem_singleton_self w) hAdj
  have hS' (e : IncidentEdge G v) (he : e ∈ S) :
      ∃ u, v ≠ u ∧ u ∉ T ∧ ∃ f : IncidentEdge G u, e.val = f.val := by
    obtain ⟨u, hu, hR, f, hf⟩ := hS e he
    rcases Finset.mem_singleton.mp hR with rfl
    exact ⟨_, hu, hw, f, hf⟩
  have hSize := readoutEightSingleton_shape_twelve hD (by omega : 1 ≤ S.card)
  have hB := readoutCut_dimer_one_active_moment hq hq₁ (by omega : D ≠ 0)
    h T v w hv hw hTr S (by omega) hS'
  rw [hSet] at hB
  have hShape : (12 : ℝ) ≤ (2 * D ^ S.card : ℕ) := by exact_mod_cast hSize
  refine hB.mono_cost ((readoutEightCoreGamma_decreasing (by norm_num) hShape).trans ?_)
  exact (le_max_right _ _).trans (le_max_left _ _)

namespace ReadoutGraphDimer

/-- The original zero-leg seed ratio with a common finite cost for
all four active masks and every D≥6. -/
theorem readoutCut_traced_seed_moment (P : ReadoutGraphDimer G) (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    (hL : h P.left = none) (hR : h P.right = none) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      readoutEightStartupDimerMoment := by
  rcases em (P.left ∈ U) with hAL | hIL <;> rcases em (P.right ∈ U) with hAR | hIR
  · have hU : P.sites ⊆ U := by
      intro v hv
      simp only [ReadoutGraphDimer.sites, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hAL
      · exact hAR
    exact (P.readoutCut_traced_initial_dimer_moment_uniform hD U hU hq hq₁ h hL hR).mono_cost (le_max_right _ _)
  · exact readoutCut_traced_seed_one_active hD hq hq₁ h U P.adjacent hAL hIR hL
  · simpa only [ReadoutGraphDimer.sites, Finset.pair_comm P.right P.left] using
      readoutCut_traced_seed_one_active hD hq hq₁ h U P.adjacent.symm hAR hIL hR
  · have hDisj : Disjoint U P.sites := by
      apply Finset.disjoint_left.mpr
      intro v hv hmem
      simp only [ReadoutGraphDimer.sites, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hIL hv
      · exact hIR hv
    exact (readoutCut_inactive_block_moment P.sites U hDisj q h (by norm_num : (0 : ℝ) ≤ 8 / 3)).mono_cost
      ((le_max_left _ _).trans (le_max_left _ _))

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

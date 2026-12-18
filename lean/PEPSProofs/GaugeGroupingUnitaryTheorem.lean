import PEPSProofs.GaugeGroupingSignTheorem

/-! Restrict the arbitrary-gauge sign theorem to independently chosen unitary bases. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory Filter
open scoped Topology

noncomputable section

namespace PEPSProofs.GaugeGrouping

variable {L p D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- One unitary basis for each ket virtual bond. -/
abbrev TorusUnitaryGauge (L D : ℕ) [NeZero L] [Fact (1 < L)] :=
  Edge (torusGraph L L) → Matrix.unitaryGroup (Fin D) ℂ

/-- Apply the same paired sign formula with a unitary basis and its inverse. -/
def torusUnitaryGroupedSign {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (U : TorusUnitaryGauge L D) : ℝ :=
  torusRealGroupedSign x block (fun e ↦ Unitary.toUnits (U e))

/-- The supremum over all admissible partitions and choices of unitary bases. -/
def torusUnitarySignSup (Labels : Type*) (B : ℕ) (x : TorusGaugeSample L p D) : ℝ :=
  sSup {s | ∃ (block : TorusVertex L L → Labels) (U : TorusUnitaryGauge L D),
    BlockComponentsBounded (torusGraph L L) block B ∧ s = torusUnitaryGroupedSign x block U}

private theorem torusUnitarySignSup_event_subset (Labels : Type*) (B : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    {x : TorusGaugeSample L p D | v < torusUnitarySignSup Labels B x} ⊆ torusLargeSignEvent Labels B v := by
  intro x hx
  let S : Set ℝ := {s | ∃ (block : TorusVertex L L → Labels) (U : TorusUnitaryGauge L D),
    BlockComponentsBounded (torusGraph L L) block B ∧ s = torusUnitaryGroupedSign x block U}
  change v < sSup S at hx
  have hb : BddAbove S := ⟨1, by
    rintro _ ⟨block, U, _, rfl⟩
    exact torusRealGroupedSign_le_one x block (fun e ↦ Unitary.toUnits (U e))⟩
  by_cases hn : S.Nonempty
  · obtain ⟨_, ⟨block, U, hblock, rfl⟩, hsign⟩ := (lt_csSup_iff hb hn).mp hx
    exact ⟨block, fun e ↦ Unitary.toUnits (U e), hblock, hsign⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hx
    exact (not_lt_of_ge hv hx).elim

/-- The manuscript's fixed-budget theorem for input-dependent unitary bases. -/
theorem torusUnitaryGrouping_fixed (p D B : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L →
      ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
        (law (TorusVertex L L × TorusEntry p D)).real
          {x | Real.exp (-c * (L : ℝ) ^ 2) < torusUnitarySignSup Labels B x} ≤
            Real.exp (-c' * (L : ℝ) ^ 2) := by
  obtain ⟨c, hc, c', hc', L₀, h⟩ := torusGaugeGrouping_fixed p D B hp hD hB
  refine ⟨c, hc, c', hc', L₀, ?_⟩
  intro L hL _ _ _ Labels
  exact (measureReal_mono (torusUnitarySignSup_event_subset Labels B (Real.exp_pos _).le)).trans (h L hL Labels)

/-- The manuscript's growing-budget theorem for input-dependent unitary bases. -/
theorem torusUnitaryGrouping_growing (p D : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (budget : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ budget n)
    (hsmall : Tendsto (fun n : ℕ ↦ (budget n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ᶠ n in atTop, 0 < g n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
        1 - Real.exp (-(g (L ^ 2)) / 4) ≤ (law (TorusVertex L L × TorusEntry p D)).real
          {x | torusUnitarySignSup Labels (budget (L ^ 2)) x ≤ (2 : ℝ) ^ (-(g (L ^ 2)))} := by
  obtain ⟨g, hpos, hg, L₀, h⟩ := torusGaugeGrouping_growing p D hp hD budget hB hsmall
  refine ⟨g, hpos, hg, L₀, ?_⟩
  intro L hL _ _ _ Labels
  refine (h L hL Labels).trans (measureReal_mono ?_)
  intro x hx
  change torusUnitarySignSup Labels (budget (L ^ 2)) x ≤ (2 : ℝ) ^ (-(g (L ^ 2)))
  exact le_of_not_gt (fun hx' ↦ hx (torusUnitarySignSup_event_subset Labels _ (by positivity) hx'))

end PEPSProofs.GaugeGrouping

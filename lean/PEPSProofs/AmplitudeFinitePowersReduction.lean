import PEPSProofs.AmplitudeFinitePowersDomains

/-! Conditional reduction of the two purity and trace-norm conclusions to the missing replica bounds. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)

/-- The two families quantified over in the paper. The radius condition is strict. -/
inductive Domain (L : ℕ) [NeZero L] [Fact (1 < L)] where
  | holes (v w : TorusVertex L L) (side : 6 ≤ L) (hne : v ≠ w) (hsep : ¬ (torusGraph L L).Adj v w)
  | last (r : ℕ) (hr : 1 ≤ r) (hfit : 4 * r < L)

namespace Domain

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def size : Domain L → ℕ
  | .holes .. => L ^ 2 - 2
  | .last r .. => 2 * r * (r + 1)

abbrev law (L D : ℕ) [NeZero L] [Fact (1 < L)] := gaussianGraphLaw (torusGraph L L) D 1

def P (t : Domain L) (D : ℕ) : gaussianGraphSamples (torusGraph L L) D 1 → ℝ :=
  match t with
  | .holes v w .. => pairPurity v w
  | .last r .. => lastPurity r

def error (t : Domain L) (D : ℕ) : gaussianGraphSamples (torusGraph L L) D 1 → ℝ :=
  match t with
  | .holes v w .. => pairError v w
  | .last r .. => lastError r

end Domain

theorem Domain.estimate {L D : ℕ} [NeZero L] [Fact (1 < L)] (t : Domain L) (hD : D ≠ 0) :
    TraceEstimate (Domain.law L D) (t.P D) (t.error D) := by
  cases t with
  | holes v w _ _ _ => exact pair_estimate hD v w
  | last r _ _ => exact last_estimate hD r

open Domain

/-- Analytic input still to be proved for each positive order. All sizes
and both geometries must share the constants, remainder and threshold. -/
def ReplicaBounds (h : ℕ) : Prop :=
  ∃ (C : ℝ) (e : ℕ → ℝ), 0 < C ∧ (∀ᶠ D in atTop, 0 ≤ e D) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      MomentEstimate (law L D) (t.P D) t.size D h C (e D)

variable {h : ℕ}

theorem ReplicaBounds.exponential (m : ReplicaBounds h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  obtain ⟨C, e, hc, _, ht, hm⟩ := m
  refine ⟨Real.exp (-3) / 4, 3 * C, by positivity, by positivity, ?_⟩
  filter_upwards [hm, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℕ)] with D hd he hD
  intro L _ _ t
  exact ⟨(hd L t).impurity he.le, (hd L t).trace_lower he.le (t.estimate hD.ne')⟩

theorem ReplicaBounds.uniform (m : ReplicaBounds (h + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      t.size ≤ 4 * D ^ h →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2 := by
  obtain ⟨C, e, hc, he, ht, hm⟩ := m
  filter_upwards [hm, uniform_purity_of_moments.{0} h hc.le he ht hε,
    uniform_trace_of_moments.{0} h hc.le he ht hε, eventually_gt_atTop (0 : ℕ)]
    with D hd hp hg hD
  intro L _ _ t hn
  refine ⟨⟨?_, hp _ hn _ _ (hd L t)⟩, hg _ hn _ _ _ (hd L t) (t.estimate hD.ne')⟩
  obtain ⟨_, hm'⟩ := hd L t
  exact integral_nonneg_of_ae (hm'.purity_range.mono fun _ hx ↦ hx.1)

theorem ReplicaBounds.positive (m : ReplicaBounds (h + 1)) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < ∫ x, lastError r x ∂law L D) := by
  filter_upwards [m.uniform (ε := 1) zero_lt_one] with D hd
  intro L _ _
  constructor
  · intro v w hL hne hsep hn
    have ht := hd L (.holes v w hL hne hsep) (by simp only [size]; omega)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, error] using ht.2.1
  · intro r hr hfit hn
    have ht := hd L (.last r hr hfit) (diamond_volume hr hn)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, error] using ht.2.1

end PEPSProofs.AmplitudeFinitePowers

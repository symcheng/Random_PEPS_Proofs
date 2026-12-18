import PEPSProofs.AmplitudeFinitePowersMeshUniform
import PEPSProofs.AmplitudeFinitePowersOrderSix

/-! Critical volumes. First choose the lower-tail cutoff, then a fixed tile width, then D. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

theorem gridBound_limit (r : ℝ) (k : ℕ) :
    Tendsto (gridBound r k) atTop (𝓝 ((3 * secondCap + 1) / r +
      gain r * (144 * markConstant / (k : ℝ) * secondCap))) := by
  have hc : Continuous (fun q : ℝ ↦
      4 * penaltyCost (k ^ 2) * q ^ 2 + (3 * secondCap + 1) / r +
      gain r * (6 * stepCost 1 * q * secondCap +
        (markConstant * q ^ 4 + 144 * markConstant / (k : ℝ)) * secondCap) +
      (2 : ℝ) ^ 38 * q ^ 2) := by fun_prop
  unfold gridBound switchRate
  simpa [Function.comp_def] using (hc.tendsto 0).comp inverse_dimension

theorem grid_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (k : ℕ), 0 < r ∧ 0 < k ∧ ∀ᶠ D : ℕ in atTop, gridBound r k D < ε := by
  have hr : Tendsto (fun n : ℕ ↦ (3 * secondCap + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using inverse_dimension.const_mul (3 * secondCap + 1)
  obtain ⟨n, hn, hp⟩ := ((hr.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  let r : ℝ := n
  let b := (3 * secondCap + 1) / r
  have hb : b < ε := hn
  have hk : Tendsto (fun k : ℕ ↦ b + gain r * (144 * markConstant / (k : ℝ) * secondCap))
      atTop (𝓝 b) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      (((inverse_dimension.const_mul (144 * markConstant)).mul_const secondCap).const_mul
        (gain r)).const_add b
  obtain ⟨k, h, hu⟩ := ((hk.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0)).exists
  exact ⟨r, k, Nat.cast_pos.mpr hp, hu, (gridBound_limit r k).eventually (gt_mem_nhds h)⟩

def purityBounds (m : ℕ → ℕ) (D : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [NeZero D] (t : Domain L),
    t.size ≤ m D → (∫ x, t.P D x ∂law L D) ≤ a}

theorem purityBounds_nonempty (m : ℕ → ℕ) (D : ℕ) : (purityBounds m D).Nonempty := by
  refine ⟨1, zero_le_one, ?_⟩
  intro L _ _ _ t _
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  simpa using integral_mono_ae hi (integrable_const 1) (hr.mono fun _ h ↦ h.2)

theorem grid_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ε ∈ purityBounds (fun n ↦ 4 * n ^ 6) D := by
  obtain ⟨r, k, hr, hk, he⟩ := grid_parameters hε
  filter_upwards [he, smallBonds_eventually, eventually_ge_atTop k] with D h hd hD
  refine ⟨hε.le, ?_⟩
  intro L _ _ _ t hn
  have hkD : k ≤ 6 * D ^ 3 := (hD.trans (Nat.le_self_pow (by decide : 3 ≠ 0) D)).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  exact (t.grid6 hd hn hk hkD hr).trans h.le

def majorantOfBounds {m : ℕ → ℕ} (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ D : ℕ in atTop, ε ∈ purityBounds m D) : PurityMajorant m where
  err D := sInf (purityBounds m D)
  nonneg D := le_csInf (purityBounds_nonempty m D) fun _ ha ↦ ha.1
  vanish := by
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun D ↦ ha.trans_le
      (le_csInf (purityBounds_nonempty m D) fun _ hu ↦ hu.1), ?_⟩
    intro b hb
    filter_upwards [h _ (half_pos hb)] with D hd
    exact (csInf_le (show BddBelow (purityBounds m D) from ⟨0, fun _ hu ↦ hu.1⟩) hd).trans_lt
      (half_lt_self hb)
  bound L D _ _ _ t hn := le_csInf (purityBounds_nonempty m D) fun _ ha ↦ ha.2 L t hn

/-- All conclusions of amp:thm:finitepowers at the first six positive orders.
The full manuscript quantifies over every positive integer. -/
theorem finite_powers_through_six (h : ℕ) (hh : h ∈ Set.Icc 1 6) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℕ, 576 ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D) ∧
    (∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ D ^ h →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ D ^ h →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  rcases Nat.eq_or_lt_of_le hh.2 with he | hl
  · subst h
    have hm : PurityMajorant (fun D ↦ 4 * D ^ 6) := majorantOfBounds fun _ hε ↦ grid_small hε
    refine ⟨exponential_through_six le_rfl, hm.positive, ?_⟩
    intro ε hε
    filter_upwards [hm.uniform hε, hm.signed_uniform hε] with D h₁ h₂
    exact fun L _ _ ↦ ⟨fun t hn ↦ h₁ L t (by omega),
      fun r hr hfit hn ↦ h₂ L r hr hfit (by omega)⟩
  exact finite_powers_through_five h ⟨hh.1, Nat.le_of_lt_succ hl⟩

end PEPSProofs.AmplitudeFinitePowers

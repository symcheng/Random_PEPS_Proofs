import PEPSProofs.GaugeGroupingSamplingCertificate

/-! Connect the growing-budget clause of `thm:invertiblegrouping` to the
same sampling event as the fixed-budget result. The event is also the
hypothesis of `torusAdaptiveSampling_relativeMSE_exp`. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace PEPSProofs.GaugeGrouping

theorem growing_sign_exponent {g : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < g n)
    (hg : Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 1 < g n := by
  filter_upwards [hpos, hg.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with n h hratio hn
  apply (Real.log_pos_iff h.le).mp
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  exact (div_pos_iff_of_pos_right hlog).mp hratio

/-- For a subcritical growing component budget, this one measurable
event supports both sampling guarantees. In particular it excludes zero norm. -/
theorem growing_sampling_event (p D : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (budget : ℕ → ℕ)
    (hb : ∀ n, 1 ≤ budget n)
    (hsmall : Tendsto (fun n : ℕ ↦ (budget n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ᶠ n in atTop, 1 < g n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
          let b := g (L ^ 2) * Real.log 2
          let good := torusGaugeSamplingEvent (L := L) (p := p) (D := D) Labels (budget (L ^ 2)) b
          Real.log 2 ≤ b ∧ MeasurableSet good ∧
          1 - Real.exp (-(g (L ^ 2)) / 4) ≤ (law (TorusVertex L L × TorusEntry p D)).real good := by
  obtain ⟨g, hg, ht, L₀, hsign⟩ := torusGaugeGrouping_growing p D hp hD budget hb hsmall
  have hlarge := growing_sign_exponent hg ht
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlarge
  refine ⟨g, hlarge, ht, max L₀ K, ?_⟩
  intro L hL _ _ _ Labels b good
  have hL' : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hgL := hK (L ^ 2) (((le_max_right L₀ K).trans hL).trans (le_self_pow₀ hL' (by decide)))
  refine ⟨le_mul_of_one_le_left (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hgL.le,
    measurableSet_torusGaugeSamplingEvent Labels _ b, ?_⟩
  have h := hsign L ((le_max_left L₀ K).trans hL) Labels
  have he : Real.exp (-b) = (2 : ℝ) ^ (-g (L ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), mul_neg, mul_comm]
  unfold good
  rw [torusGaugeSamplingEvent_measure Labels _ b hp hD, he,
    ← probReal_compl_eq_one_sub (isOpen_torusLargeSignEvent Labels _ (by positivity)).measurableSet]
  exact h

/-- One proposal, chosen after the input, works for every positive sample
count. Compare with all proposals covering the nonzero weights, including
ones assigning mass to zero-weight records. -/
theorem ideal_sampling_on_event {L p D B : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    {Labels : Type*} {b : ℝ} (hb : Real.log 2 ≤ b) {x : TorusGaugeSample L p D}
    (hx : x ∈ torusGaugeSamplingEvent Labels B b)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (hadm : BlockComponentsBounded (torusGraph L L) block B) :
    let s := torusRealGroupedSign x block G
    let w := torusPairedWeight x block G
    0 < s ∧ s ≤ Real.exp (-b) ∧
      ∃ q : PMF (TorusPairedRecord (D := D) block),
        (∀ j, (q j).toReal = |w j| / (∑ k, |w k|)) ∧
        (∀ j, w j ≠ 0 → 0 < (q j).toReal) ∧
        ∀ M : ℕ, 0 < M →
          let μ := Measure.pi (fun _ : Fin M ↦ q.toMeasure)
          let X := torusPairedEstimate M x block G q
          (∫ ω, X ω ∂μ) = torusGaugeNormSq x ∧
          torusPairedRelativeMSE M x block G q = (s⁻¹ ^ 2 - 1) / M ∧
          (∀ r : PMF (TorusPairedRecord (D := D) block), (∀ j, w j ≠ 0 → 0 < (r j).toReal) →
            variance X μ ≤ variance (torusPairedEstimate M x block G r)
              (Measure.pi (fun _ : Fin M ↦ r.toMeasure))) ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 →
            let P := idealProposalSuccessProbability M w q ε
            ((1 + ε) * M * s < 1 → P = 0) ∧
            (∀ δ : ℝ, 0 < δ → δ < 2 → (M : ℝ) ≤ s ^ (-2 + δ) →
              P ≤ 3 * Real.sqrt s + 2 * s ^ (δ / 2)) ∧
            (∀ δ : ℝ, 0 < δ → δ < 2 → (M : ℝ) ≤ Real.exp ((2 - δ) * b) →
              P ≤ 3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2))) := by
  intro s w
  have hs : 0 < s := torusRealGroupedSign_pos x hx.1 block G
  have hs' : s ≤ Real.exp (-b) := le_of_not_gt fun h ↦ hx.2 ⟨block, G, hadm, h⟩
  have hhalf : s ≤ 1 / 2 := calc
    _ ≤ Real.exp (-b) := hs'
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hb)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  obtain ⟨q, hq, hsupport, hmin⟩ := torusPairedIdeal_exists x hx.1 block G
  refine ⟨hs, hs', q, hq, hsupport, ?_⟩
  intro M hM μ X
  have hmean := torusPairedEstimate_mean_variance hM x block G q hsupport
  refine ⟨hmean.1, (hmin M hM).1, (hmin M hM).2, ?_⟩
  intro ε hε hε' P
  have h := torusPairedIdeal_success_bounds hM x block G q hq hs hhalf hε hε'
  exact ⟨h.1, h.2, fun δ hδ hδ' hsize ↦
    torusPairedIdeal_success_le_exp hM x block G hadm q hq hs hε hε' hδ hδ' hb hx.2 hsize⟩

end PEPSProofs.GaugeGrouping

#print axioms PEPSProofs.GaugeGrouping.growing_sign_exponent
#print axioms PEPSProofs.GaugeGrouping.growing_sampling_event
#print axioms PEPSProofs.GaugeGrouping.ideal_sampling_on_event

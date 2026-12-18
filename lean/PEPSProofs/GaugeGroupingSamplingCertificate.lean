import PEPSProofs.GaugeGroupingAdaptiveSampling
import PEPSProofs.GaugeGroupingNormPositivity
import PEPSProofs.GaugeGroupingSignTheorem
import PEPSProofs.GaugeGroupingTorusIdeal

/-! The paired importance sampler in `cor:gaugeideal` on the uniform event of
`thm:invertiblegrouping`. The proposal may assign zero mass to zero weights. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace PEPSProofs.GaugeGrouping

variable {L p D B : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] {Labels : Type*}

/-- A nonzero state has a strictly positive sign in every representation. -/
theorem torusRealGroupedSign_pos (x : TorusGaugeSample L p D) (hZ : 0 < torusGaugeNormSq x)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) :
    0 < torusRealGroupedSign x block G := by
  rw [torusRealGroupedSign_eq_paired]
  have hw : 0 < ∑ j, torusPairedWeight x block G j := (torusPairedWeight_sum x block G).symm ▸ hZ
  exact div_pos hw (hw.trans_le (Finset.sum_le_sum fun _ _ ↦ le_abs_self _))

/-- The actual i.i.d. sample mean used by `idealProposalSuccessProbability`. -/
def torusPairedEstimate (M : ℕ) (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (q : PMF (TorusPairedRecord (D := D) block)) (ω : Fin M → TorusPairedRecord (D := D) block) : ℝ :=
  (∑ i, torusPairedWeight x block G (ω i) / (q (ω i)).toReal) / M

/-- Squared error relative to the target `Z = ‖ψ‖²`, averaged over the product law. -/
def torusPairedRelativeMSE (M : ℕ) (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (q : PMF (TorusPairedRecord (D := D) block)) : ℝ :=
  (∫ ω, (torusPairedEstimate M x block G q ω - torusGaugeNormSq x) ^ 2
      ∂Measure.pi (fun _ : Fin M ↦ q.toMeasure)) / torusGaugeNormSq x ^ 2

/-- The real estimator is unbiased even if the proposal omits zero-weight records.
Hence its relative MSE is its variance divided by `Z²`. -/
theorem torusPairedEstimate_mean_variance {M : ℕ} (hM : 0 < M) (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (q : PMF (TorusPairedRecord (D := D) block))
    (hsupp : ∀ j, torusPairedWeight x block G j ≠ 0 → 0 < (q j).toReal) :
    let μ := Measure.pi (fun _ : Fin M ↦ q.toMeasure)
    let X := torusPairedEstimate M x block G q
    (∫ ω, X ω ∂μ) = torusGaugeNormSq x ∧
      variance X μ / torusGaugeNormSq x ^ 2 = torusPairedRelativeMSE M x block G q := by
  intro μ X
  let w := torusPairedWeight x block G
  let f := fun j ↦ w j / (q j).toReal
  have hf : (∫ j, f j ∂q.toMeasure) = torusGaugeNormSq x := by
    have h := importance_sample_mean (fun j ↦ (w j : ℂ)) q
      (fun j hj ↦ hsupp j (fun hz ↦ hj (by simp [w, hz])))
    simpa only [importanceSample, Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
      ← Complex.ofReal_sum, Complex.ofReal_inj, w, torusPairedWeight_sum, f, div_eq_inv_mul] using h
  have hi (i : Fin M) : (∫ ω, f (ω i) ∂μ) = torusGaugeNormSq x := by
    have he := measurePreserving_eval (fun _ : Fin M ↦ q.toMeasure) i
    have h := integral_map he.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable
    rw [he.map_eq, hf] at h
    exact h.symm
  have hmean : (∫ ω, X ω ∂μ) = torusGaugeNormSq x := by
    change (∫ ω, (∑ i, f (ω i)) / M ∂μ) = _
    rw [integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral (Integrable.of_finite (f := X) (μ := μ)).aemeasurable, hmean]
  rfl

/-- The sharp variance bound holds for every proposal covering the nonzero weights.
Lifting the real samples to `ℂ` preserves their squared error. -/
theorem torusPaired_relative_variance {M : ℕ} (hM : 0 < M) (x : TorusGaugeSample L p D)
    (hZ : 0 < torusGaugeNormSq x) (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (q : PMF (TorusPairedRecord (D := D) block))
    (hsupp : ∀ j, torusPairedWeight x block G j ≠ 0 → 0 < (q j).toReal) :
    let s := torusRealGroupedSign x block G
    let w := torusPairedWeight x block G
    (s⁻¹ ^ 2 - 1) / M ≤ torusPairedRelativeMSE M x block G q ∧
      ((∀ j, (q j).toReal = |w j| / (∑ k, |w k|)) →
        torusPairedRelativeMSE M x block G q = (s⁻¹ ^ 2 - 1) / M) := by
  let w := torusPairedWeight x block G
  have hsum : (∑ j, (w j : ℂ)) = (torusGaugeNormSq x : ℂ) := by
    rw [← Complex.ofReal_sum, torusPairedWeight_sum]
  have h := importance_pmf_relative_variance hM (fun j ↦ (w j : ℂ)) q
    (fun j hj ↦ hsupp j (fun hz ↦ hj (by simp [w, hz]))) _ hZ hsum
  dsimp only at h ⊢
  simp only [hsum, importanceSample, Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_sub, absoluteSum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  rw [torusRealGroupedSign_eq_paired, torusPairedWeight_sum]
  simpa only [torusPairedRelativeMSE, torusPairedEstimate, div_eq_inv_mul] using h

/-- There is one normalized absolute-weight proposal for all sample counts.
It attains the sharp relative MSE bound and minimizes the variance among all
proposals covering the nonzero paired weights. -/
theorem torusPairedIdeal_exists (x : TorusGaugeSample L p D) (hZ : 0 < torusGaugeNormSq x)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) :
    let w := torusPairedWeight x block G
    ∃ q : PMF (TorusPairedRecord (D := D) block),
      (∀ j, (q j).toReal = |w j| / (∑ k, |w k|)) ∧
      (∀ j, w j ≠ 0 → 0 < (q j).toReal) ∧
      ∀ M : ℕ, 0 < M →
        torusPairedRelativeMSE M x block G q = ((torusRealGroupedSign x block G)⁻¹ ^ 2 - 1) / M ∧
        ∀ r : PMF (TorusPairedRecord (D := D) block), (∀ j, w j ≠ 0 → 0 < (r j).toReal) →
          variance (torusPairedEstimate M x block G q) (Measure.pi (fun _ : Fin M ↦ q.toMeasure)) ≤
            variance (torusPairedEstimate M x block G r) (Measure.pi (fun _ : Fin M ↦ r.toMeasure)) := by
  intro w
  have hsum : 0 < ∑ j, w j := (torusPairedWeight_sum x block G).symm ▸ hZ
  have hA : 0 < ∑ j, |w j| := hsum.trans_le (Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
  obtain ⟨q, hq⟩ := importance_ideal_pmf_exists (fun j ↦ (w j : ℂ)) (by
    simpa only [absoluteSum, Complex.norm_real, Real.norm_eq_abs] using hA)
  simp only [absoluteSum, Complex.norm_real, Real.norm_eq_abs] at hq
  have hsupp (j) (hj : w j ≠ 0) : 0 < (q j).toReal := by
    rw [hq]
    exact div_pos (abs_pos.mpr hj) hA
  refine ⟨q, hq, hsupp, fun M hM ↦ ?_⟩
  have heq := (torusPaired_relative_variance hM x hZ block G q hsupp).2 hq
  refine ⟨heq, fun r hr ↦ ?_⟩
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hZ)).mp
  rw [(torusPairedEstimate_mean_variance hM x block G q hsupp).2,
    (torusPairedEstimate_mean_variance hM x block G r hr).2]
  exact heq.le.trans (torusPaired_relative_variance hM x hZ block G r hr).1

/-- Both sampling conclusions use the same input event. Removing zero states costs
no Gaussian probability, regardless of the partitions or gauges chosen later. -/
def torusGaugeSamplingEvent (Labels : Type*) (B : ℕ) (b : ℝ) : Set (TorusGaugeSample L p D) :=
  {x | 0 < torusGaugeNormSq x ∧ x ∉ torusLargeSignEvent Labels B (Real.exp (-b))}

theorem measurableSet_torusGaugeSamplingEvent (Labels : Type*) (B : ℕ) (b : ℝ) :
    MeasurableSet (torusGaugeSamplingEvent (L := L) (p := p) (D := D) Labels B b) := by
  have hZ : Continuous (fun x : TorusGaugeSample L p D ↦ torusGaugeNormSq x) := by
    simp only [torusGaugeNormSq, graphInsertedBondNetwork, torusGaugeTensor, coordinate_apply]
    fun_prop
  exact (isOpen_lt continuous_const hZ).measurableSet.inter
    (isOpen_torusLargeSignEvent Labels B (Real.exp_pos (-b)).le).measurableSet.compl

/-- The sampling event has the same probability as the uniform sign event. -/
theorem torusGaugeSamplingEvent_measure (Labels : Type*) (B : ℕ) (b : ℝ)
    (hp : 2 ≤ p) (hD : 2 ≤ D) :
    (law (TorusVertex L L × TorusEntry p D)).real (torusGaugeSamplingEvent Labels B b) =
      1 - (law (TorusVertex L L × TorusEntry p D)).real
        (torusLargeSignEvent Labels B (Real.exp (-b))) := by
  rw [← probReal_compl_eq_one_sub
    (isOpen_torusLargeSignEvent Labels B (Real.exp_pos (-b)).le).measurableSet]
  apply measureReal_congr
  filter_upwards [torusGaugeNormSq_ae_pos hp hD] with x hx
  exact propext (and_iff_right hx)

/-- Conditional on any input in the sampling event, the full-support adaptive
estimator has the lower bound of `cor:gaugeideal`. Here `b = c * L ^ 2` on the
fixed-budget event. No finiteness of the mean-square error is assumed. -/
theorem torusAdaptiveSampling_relativeMSE_exp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (x : TorusGaugeSample L p D) {b : ℝ} (hb : 0 ≤ b)
    (hx : x ∈ torusGaugeSamplingEvent Labels B b)
    (past : ℕ → MeasurableSpace Ω) (hle : ∀ i < M, past i ≤ mΩ)
    (block : ℕ → Ω → TorusVertex L L → Labels) (G : ℕ → Ω → TorusGauge L D)
    (hblock : ∀ i < M, ∀ ω, BlockComponentsBounded (torusGraph L L) (block i ω) B)
    (q : ∀ i ω, PMF (TorusPairedRecord (D := D) (block i ω)))
    (hq : ∀ i ω j, 0 < (q i ω j).toReal)
    (X : ℕ → Ω → ℝ) (hX : ∀ i < M, Measurable (X i))
    (hknown : ∀ j i, j < i → i < M → Measurable[past i] (X j))
    (hlaw : ∀ i < M, ∀ᵐ ω ∂μ, (condExpKernel μ (past i) ω).map (X i) =
      letI : MeasurableSpace (TorusPairedRecord (D := D) (block i ω)) := ⊤
      (q i ω).toMeasure.map (fun j ↦ torusPairedWeight x (block i ω) (G i ω) j / (q i ω j).toReal)) :
    ENNReal.ofReal ((Real.exp (2 * b) - 1) / M) ≤
      ∫⁻ ω, ENNReal.ofReal ((((∑ i ∈ Finset.range M, X i ω) / M - torusGaugeNormSq x) / torusGaugeNormSq x) ^ 2) ∂μ := by
  have h := torusAdaptiveSampling_relativeMSE M hM x hx.1 (Real.exp_pos (-b))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)) hx.2 past hle block G hblock q hq X hX hknown hlaw
  rw [Real.exp_neg, inv_inv, ← Real.exp_nat_mul, Nat.cast_ofNat] at h
  exact h

/-- The fixed-budget event of `thm:invertiblegrouping` supports the whole of
`cor:gaugeideal`. After observing the input one may choose any admissible partition
and any invertible gauges. A single optimal PMF works for all budgets and tolerances.
On this same event `torusAdaptiveSampling_relativeMSE_exp` covers adaptive draws. -/
theorem torusGaugeGrouping_fixed_sampling (p D B : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
        let b := c * (L : ℝ) ^ 2
        let good := torusGaugeSamplingEvent (L := L) (p := p) (D := D) Labels B b
        Real.log 2 ≤ b ∧ MeasurableSet good ∧
        1 - Real.exp (-c' * (L : ℝ) ^ 2) ≤ (law (TorusVertex L L × TorusEntry p D)).real good ∧
        ∀ x ∈ good, ∀ (block : TorusVertex L L → Labels) (G : TorusGauge L D),
          BlockComponentsBounded (torusGraph L L) block B →
          let s := torusRealGroupedSign x block G
          let w := torusPairedWeight x block G
          0 < s ∧ s ≤ Real.exp (-b) ∧
          ∃ q : PMF (TorusPairedRecord (D := D) block),
            (∀ j, (q j).toReal = |w j| / (∑ k, |w k|)) ∧
            ∀ M : ℕ, 0 < M →
              torusPairedRelativeMSE M x block G q = (s⁻¹ ^ 2 - 1) / M ∧
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                let P := idealProposalSuccessProbability M w q ε
                ((1 + ε) * M * s < 1 → P = 0) ∧
                (∀ δ : ℝ, 0 < δ → δ < 2 → (M : ℝ) ≤ s ^ (-2 + δ) →
                  P ≤ 3 * Real.sqrt s + 2 * s ^ (δ / 2)) ∧
                (∀ δ : ℝ, 0 < δ → δ < 2 → (M : ℝ) ≤ Real.exp ((2 - δ) * b) →
                  P ≤ 3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2))) := by
  obtain ⟨c, hc, c', hc', L₀, hsign⟩ := torusGaugeGrouping_fixed p D B hp hD hB
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.log 2 / c)
  refine ⟨c, hc, c', hc', max L₀ K, ?_⟩
  intro L hL _ _ _ Labels b good
  have hb : Real.log 2 ≤ b := by
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    have hKL : (K : ℝ) ≤ L := by exact_mod_cast (le_max_right L₀ K).trans hL
    unfold b
    rw [mul_comm, ← div_le_iff₀ hc]
    exact hK.trans (hKL.trans (le_self_pow₀ hL₁ (by decide)))
  refine ⟨hb, measurableSet_torusGaugeSamplingEvent Labels B b, ?_, ?_⟩
  · unfold good
    rw [torusGaugeSamplingEvent_measure Labels B b hp hD]
    apply sub_le_sub_left
    simpa only [b, neg_mul] using hsign L ((le_max_left L₀ K).trans hL) Labels
  intro x hx block G hadm s w
  have hs : 0 < s := torusRealGroupedSign_pos x hx.1 block G
  have hs' : s ≤ Real.exp (-b) := le_of_not_gt fun h ↦ hx.2 ⟨block, G, hadm, h⟩
  have hhalf : s ≤ 1 / 2 := calc
    _ ≤ Real.exp (-b) := hs'
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hb)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  obtain ⟨q, hq, _, hopt⟩ := torusPairedIdeal_exists x hx.1 block G
  refine ⟨hs, hs', q, hq, fun M hM ↦ ⟨(hopt M hM).1, ?_⟩⟩
  intro ε hε hε' P
  have hfinite := torusPairedIdeal_success_bounds hM x block G q hq hs hhalf hε hε'
  exact ⟨hfinite.1, hfinite.2, fun δ hδ hδ' hsize ↦
    torusPairedIdeal_success_le_exp hM x block G hadm q hq hs hε hε' hδ hδ' hb hx.2 hsize⟩

end PEPSProofs.GaugeGrouping

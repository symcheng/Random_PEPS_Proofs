import PEPSProofs.BiasConstantFixed
import PEPSProofs.CircuitBias

/-! The probability in `bias:thm:constant` is on the original Gaussian
sample space. A circuit acts measurably on any measurable collection of
inputs, including on exceptional inputs to division and comparisons. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs.Circuit

variable {Ω X : Type} [MeasurableSpace X] {Γ Δ : Set (Wire Ω)} {n : ℕ}

theorem Builds.measurable_comp (h : Builds Γ n Δ) (T : X → Ω)
    (hΓ : ∀ f ∈ Γ, Measurable fun x ↦ f (T x)) :
    ∀ f ∈ Δ, Measurable fun x ↦ f (T x) := by
  induction h with
  | read h => exact fun f hf ↦ hΓ f (h hf)
  | const c =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact measurable_const
  | add _ _ ih₁ ih₂ =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact (ih₁ hΓ _ rfl).add (ih₂ hΓ _ rfl)
  | sub _ _ ih₁ ih₂ =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact (ih₁ hΓ _ rfl).sub (ih₂ hΓ _ rfl)
  | mul _ _ ih₁ ih₂ =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact (ih₁ hΓ _ rfl).mul (ih₂ hΓ _ rfl)
  | div _ _ ih₁ ih₂ =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact (ih₁ hΓ _ rfl).div (ih₂ hΓ _ rfl)
  | conj _ ih =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact continuous_star.measurable.comp (ih hΓ _ rfl)
  | re _ ih =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact Complex.continuous_ofReal.measurable.comp (Complex.measurable_re.comp (ih hΓ _ rfl))
  | threshold t u v _ ih =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact Measurable.ite (measurableSet_le measurable_const
      (Complex.measurable_re.comp (ih hΓ _ rfl))) measurable_const measurable_const
  | both _ _ ih₁ ih₂ =>
    intro f hf
    exact hf.elim (ih₁ hΓ f) (ih₂ hΓ f)
  | seq _ _ ih₁ ih₂ =>
    apply ih₂
    intro f hf
    exact hf.elim (hΓ f) (ih₁ hΓ f)
  | inputs _ hs ih => exact ih (fun f hf ↦ hΓ f (hs hf))
  | outputs _ hs ih => exact fun f hf ↦ ih hΓ f (hs hf)
  | bound _ _ ih => exact ih hΓ

theorem RealEval.measurable_comp {E : Ω → Arithmetic ℝ} (h : RealEval Γ E) (T : X → Ω)
    (hΓ : ∀ f ∈ Γ, Measurable fun x ↦ f (T x)) :
    Measurable fun x ↦ (E (T x)).run.1 := by
  obtain ⟨_, _, h⟩ := h
  have hv := Complex.measurable_re.comp (h.measurable_comp T hΓ _ rfl)
  simpa only [Function.comp_def, Complex.ofReal_re] using hv

end PEPSProofs.Circuit

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem measurable_success (C : ℕ) (μ : ℂ) (σ ε η : ℝ) :
    MeasurableSet {x : nativeTorusSamples L 2 2 |
      let A := sampleRows μ σ x
      |(algorithm C ε η A).run.1 - nativeTorusSquaredNorm A| ≤ ε * nativeTorusSquaredNorm A} := by
  have he : Measurable fun x : nativeTorusSamples L 2 2 ↦
      (algorithm C ε η (sampleRows μ σ x)).run.1 := by
    apply (Circuit.bias C ε η).measurable_comp (sampleRows μ σ)
    rintro f ⟨v, s, i, rfl⟩
    simp only [sampleRows, nativeTorusGaussianRows, coordinate_apply]
    fun_prop
  have hz : Measurable fun x : nativeTorusSamples L 2 2 ↦
      nativeTorusSquaredNorm (sampleRows μ σ x) := by
    simp_rw [← norm_univ]
    exact (measurable_normalized μ σ Finset.univ).const_mul _
  exact measurableSet_le (continuous_abs.measurable.comp (he.sub hz)) (hz.const_mul _)

/-- Accuracy, the arithmetic circuit, all-input cost, and a measurable
success event refer to the very same positive estimator. -/
theorem fixed_bias_certified :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 →
        Circuit.RealEval (Circuit.nativeRows (L := m) (p := 2) (D := 2)) (algorithm C ε η) ∧
        (∀ A : NativeTorusRows m 2 2,
          0 < (algorithm C ε η A).run.1 ∧
          ((algorithm C ε η A).run.2.toAdd : ℝ) ≤ prefactor C * (m * m : ℕ) *
            (((m * m : ℕ) : ℝ) / (ε * η)) ^ (2 * (32 : ℕ) * Real.log 2 / rate)) ∧
        let good := {x : nativeTorusSamples m 2 2 |
          let A := sampleRows μ σ x
          |(algorithm C ε η A).run.1 - nativeTorusSquaredNorm A| ≤ ε * nativeTorusSquaredNorm A}
        MeasurableSet good ∧ 1 - η ≤ (nativeTorusLaw m 2 2).real good := by
  obtain ⟨C, hC, h⟩ := fixed_bias
  refine ⟨C, hC, ?_⟩
  intro m hm μ σ ε η hσ hκ hε hε' hη hη'
  let _ : NeZero m := ⟨by omega⟩
  let _ : Fact (1 < m) := ⟨by omega⟩
  let _ : Fact (2 < m) := ⟨by omega⟩
  have hA := h m hm μ σ ε η hσ hκ hε hε' hη hη'
  exact ⟨Circuit.bias C ε η, hA.1, measurable_success C μ σ ε η, hA.2⟩

end PEPSProofs.BiasConstant

#print axioms PEPSProofs.Circuit.Builds.measurable_comp
#print axioms PEPSProofs.Circuit.RealEval.measurable_comp
#print axioms PEPSProofs.BiasConstant.measurable_success
#print axioms PEPSProofs.BiasConstant.fixed_bias_certified

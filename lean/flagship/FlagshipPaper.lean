import FlagshipResults

/-!
Paper-facing statements. The polynomial coefficients precede the choice
of torus, input, query and tolerances. All outputs hold on one measurable
event, and the arithmetic budget holds even outside that event.
-/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.Flagship.Paper

open FrontierFive LowCorner

/-- A bound on the outer probability of failure suffices even before
proving measurability of the failure predicate. -/
private theorem good_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : ℝ} {bad : Set Ω} (h : μ.real bad ≤ η) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - η ≤ μ.real good ∧ ∀ x ∈ good, x ∉ bad := by
  have hm := measurableSet_toMeasurable μ bad
  refine ⟨(toMeasurable μ bad)ᶜ, hm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm, Measure.real, measure_toMeasurable]
    exact sub_le_sub_left h _
  · exact fun _ hx hb ↦ hx (subset_toMeasurable μ bad hb)

/-- One polynomial suffices for all side lengths and tolerances. -/
def NormApproximation (D p : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ a : ℕ, ∀ (L : ℕ) (_hL : 3 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
    ∃ evaluate : SquareTorusRows L D p → Arithmetic ℝ,
      Circuit.NormEval evaluate ∧
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ K * ((L * L : ℕ) / (ε * η)) ^ a) ∧
      ∃ good : Set (gaussianGraphSamples (torusGraph L L) D p), MeasurableSet good ∧
        1 - η ≤ (gaussianGraphLaw (torusGraph L L) D p).real good ∧
        ∀ x ∈ good,
          let T := gaussianGraphRows x
          |(evaluate T).run.1 - graphSquaredNorm T| ≤ ε * graphSquaredNorm T

private theorem norm_approximation (D p : ℕ) (h : Pair D p) : NormApproximation D p := by
  obtain ⟨K, hK, a, ha⟩ := Release.PolynomialCost.norm D p (scale D 1) exponent
  refine ⟨K, hK, a, ?_⟩
  intro L hL
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by have := h.bounds.2.2.1; omega⟩
  intro ε η he he' ht ht'
  obtain ⟨E, hE, work, fail⟩ := (Flagship.lowCorner L D p hL h).1.norm he he' ht ht'
  obtain ⟨G, hG, hμ, ok⟩ := good_event fail
  refine ⟨E, hE, ?_, G, hG, hμ, ?_⟩
  · intro T
    exact (work T).trans ((le_abs_self _).trans
      (ha (L * L) (by nlinarith) ε η he he'.le ht ht'.le))
  · exact fun x hx ↦ le_of_not_gt (ok x hx)

/-- Simultaneous success for the four requested outputs with a common
failure budget. The measurement data are fixed before drawing the tensors. -/
def ObservableApproximation (D p : ℕ) [NeZero p] : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℝ, 0 ≤ K ∧ ∃ a : ℕ, ∀ (L : ℕ) (_hL : 3 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    ∀ (X : Finset (TorusVertex L L)) (_hm : X.card ≤ m) (φ : X → Fin p → ℂ)
      (_hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
      (_hO : O.IsHermitian) (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
      (_ha : A.IsHermitian) (_hb : B.IsHermitian) (_hA : ‖A‖ ≤ 1) (_hB : ‖B‖ ≤ 1)
      (ε η : ℝ), 0 < ε → ε < 1 → 0 < η → η < 1 →
    ∃ evaluate : SquareTorusRows L D p → Arithmetic FiveObservableOutputs,
      Circuit.ObservablesEval Circuit.rows evaluate ∧
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ K * ((L * L : ℕ) / (ε * η)) ^ a) ∧
      ∃ good : Set (gaussianGraphSamples (torusGraph L L) D p), MeasurableSet good ∧
        1 - η ≤ (gaussianGraphLaw (torusGraph L L) D p).real good ∧
        ∀ x ∈ good,
          let T := gaussianGraphRows x
          let ψ := fun Y ↦ (exteriorCut (torusGraph L L) Y).cutWavefunction T
          let n := projectedStateNorm (ψ X) φ
          let q := n / observableStateNorm (ψ X)
          let e := normalizedObservableExpectation (ψ X) O
          let corr := normalizedObservableExpectation (ψ {i, j}) (pairProductObservable i j hij A B) -
            normalizedObservableExpectation (ψ {i}) (singletonObservable i A) *
              normalizedObservableExpectation (ψ {j}) (singletonObservable j B)
          let r := (evaluate T).run.1
          |r.bornProbability - q| ≤ ε * q ∧ |r.projectedNorm - n| ≤ ε * n ∧
            ‖(r.expectation : ℂ) - e‖ ≤ ε * ‖O‖ ∧ ‖(r.connectedCorrelation : ℂ) - corr‖ ≤ ε

/-- ext:thm:fullobservables in the order (physical, bond) for the exclusion. -/
theorem fullObservables (p D : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (hne : (p, D) ≠ (2, 2)) :
    letI : NeZero p := ⟨by omega⟩
    ObservableApproximation D p := by
  let : NeZero p := ⟨by omega⟩
  intro m hm
  obtain ⟨K, hK, a, ha⟩ := Release.PolynomialCost.uniform_outputs D p m
    (paperScale D p (max m 2)) (paperExponent D p)
  refine ⟨K, hK, a, ?_⟩
  intro L hL
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  intro X hx φ hφ O hO i j hij A B hA hB ha' hb' ε η he he' ht ht'
  obtain ⟨E, hE, work, fail⟩ := (Flagship.fullObservables L D p hL hp hD hne).1
    hm X hx φ hφ O hO i j hij A B hA hB ha' hb' he he' ht ht'
  obtain ⟨G, hG, hμ, ok⟩ := good_event fail
  refine ⟨E, hE, ?_, G, hG, hμ, ?_⟩
  · intro T
    exact (work T).trans ((le_abs_self _).trans
      (ha (L * L) (by nlinarith) ε η he he'.le ht ht'.le))
  · intro x hx
    exact ⟨le_of_not_gt fun h ↦ ok x hx (.inl (.inl h)),
      le_of_not_gt fun h ↦ ok x hx (.inl (.inr h)),
      le_of_not_gt fun h ↦ ok x hx (.inr (.inl h)),
      le_of_not_gt fun h ↦ ok x hx (.inr (.inr h))⟩

/-- fd:thm:lowcorner. The response uses the original jointly sampled ratios
and cavity states, with constants 200 and 100 and rate 49/50. -/
theorem lowCorner (D p : ℕ) (h : (D = 3 ∧ p = 2) ∨ (D = 4 ∧ p = 2) ∨ (D = 2 ∧ p = 3)) :
    letI : NeZero p := ⟨by omega⟩
    (∀ (L : ℕ) (_hL : 3 ≤ L),
      letI : NeZero L := ⟨by omega⟩
      letI : Fact (1 < L) := ⟨by omega⟩
      letI : Fact (2 < L) := ⟨by omega⟩
      Response L D p) ∧ NormApproximation D p ∧ ObservableApproximation D p := by
  let : NeZero p := ⟨by omega⟩
  have hne : (p, D) ≠ (2, 2) := by simp only [ne_eq, Prod.mk.injEq]; omega
  refine ⟨?_, norm_approximation D p h, fullObservables p D (by omega) (by omega) hne⟩
  intro L hL
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  exact (Flagship.lowCorner L D p hL h).1.moments

end PEPSProofs.Flagship.Paper

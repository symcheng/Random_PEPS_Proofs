import PEPSProofs.LowCornerReadout

/-! Algorithmic consequences of sector decay. The cost and error events use
the original v1.0 circuit evaluators and the complex Hermitian targets. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.LowCorner

open FrontierFive

/-- One deterministic evaluator simultaneously estimates four quantities.
The operator and all measurement choices are fixed before the Gaussian draw. -/
def ObservableGuarantees (L D p : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]
    (C : ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ (X : Finset (TorusVertex L L)) (_hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (_hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (_hHermO : O.IsHermitian) (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (_hHermA : A.IsHermitian) (_hHermB : B.IsHermitian) (_hA : ‖A‖ ≤ 1) (_hB : ‖B‖ ≤ 1)
    {ε η : ℝ} (_hε : 0 < ε) (_hε1 : ε < 1) (_hη : 0 < η) (_hη1 : η < 1),
    let ψ := fun X (x : gaussianGraphSamples (torusGraph L L) D p) ↦
      (exteriorCut (torusGraph L L) X).cutWavefunction (gaussianGraphRows x)
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let n := fun x ↦ projectedStateNorm (ψ X x) φ
    let q := fun x ↦ n x / observableStateNorm (ψ X x)
    let e := fun x ↦ normalizedObservableExpectation (ψ X x) O
    let corr := fun x ↦ normalizedObservableExpectation (ψ {i, j} x) (pairProductObservable i j hij A B) -
      normalizedObservableExpectation (ψ {i} x) (singletonObservable i A) *
        normalizedObservableExpectation (ψ {j} x) (singletonObservable j B)
    ∃ evaluate : SquareTorusRows L D p → Arithmetic FiveObservableOutputs,
      Circuit.ObservablesEval Circuit.rows evaluate ∧
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ uniformObservablesCostBound (L * L) D p m (C (max m 2)) β ε η) ∧
      μ.real {x |
        let r := (evaluate (gaussianGraphRows x)).run.1
        (|r.bornProbability - q x| > ε * q x ∨ |r.projectedNorm - n x| > ε * n x) ∨
          ‖(r.expectation : ℂ) - e x‖ > ε * ‖O‖ ∨ ‖(r.connectedCorrelation : ℂ) - corr x‖ > ε} ≤ η

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

theorem observables_of_exterior (hp : 2 ≤ p) (hD : 2 ≤ D) {C : ℕ → ℝ} {β : ℝ}
    (hC : ∀ m, 0 < C m) (hβ : 0 < β)
    (hloc : ∀ m, FixedExteriorDecay (torusGraph L L) D p m (C m) β) :
    ObservableGuarantees L D p C β := by
  intro m hm X hx φ hφ O hO i j hij A B ha hb hA hB ε η hε hε1 hη hη1
  exact fullObservables_of_exteriorDecay hp hD hm (hC _) hβ (hloc (max m 2))
    X hx φ hφ O hO i j hij A B ha hb hA hB hε hε1 hη hη1

/-- All three clauses of the new low-dimensional theorem.
The scale and exponent are independent of L and of the tolerances. -/
structure Guarantees (L D p : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p] : Prop where
  moments : Response L D p
  norm :
    ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
      ∃ evaluate : SquareTorusRows L D p → Arithmetic ℝ,
        Circuit.NormEval evaluate ∧
        (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤
          uniformNormCostBound (L * L) D p (scale D 1) exponent ε η) ∧
        (gaussianGraphLaw (torusGraph L L) D p).real {x |
          |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
            ε * graphSquaredNorm (gaussianGraphRows x)} ≤ η
  observables : ObservableGuarantees L D p (scale D) exponent

theorem of_sectors (h : Pair D p) (hsec : SectorDecay L D p) : Guarantees L D p := by
  have ⟨hD, _, hp, _⟩ := h.bounds
  refine ⟨response h hsec, ?_, observables_of_exterior hp hD (scale_pos D) exponent_pos
      (exterior h hsec)⟩
  intro ε η he he' ht ht'
  exact norm_of_exteriorDecay hD hp (le_refl 1) (scale_pos D 1) exponent_pos
    he he' ht ht' (exterior h hsec 1)

instance (D p : ℕ) : Decidable (Pair D p) := by
  unfold Pair
  infer_instance

noncomputable def paperScale (D p m : ℕ) :=
  if Pair D p then scale D m else fullExteriorConstant D m

noncomputable def paperExponent (D p : ℕ) :=
  if Pair D p then exponent else fullExteriorExponent D

/-- There are exactly three pairs in the difference of the two ranges. -/
theorem dimensions (D p : ℕ) :
    (2 ≤ p ∧ 2 ≤ D ∧ (p, D) ≠ (2, 2)) ↔ Pair D p ∨ FullObservablesDimensions p D := by
  simp only [Pair, FullObservablesDimensions, ne_eq, Prod.mk.injEq]
  omega

theorem all_outputs (hp : 2 ≤ p) (hD : 2 ≤ D) (hne : (p, D) ≠ (2, 2))
    (low : Pair D p → Guarantees L D p) :
    ObservableGuarantees L D p (paperScale D p) (paperExponent D p) := by
  by_cases h : Pair D p
  · simpa only [paperScale, paperExponent, ite_eq_left h] using (low h).observables
  · have hd := ((dimensions D p).mp ⟨hp, hD, hne⟩).resolve_left h
    simpa only [paperScale, paperExponent, ite_eq_right h] using
      (observables_of_exterior (L := L) hp hD (fullExteriorConstant_pos D)
        (fullExteriorExponent_pos D) (fullObservables_fixedExteriorDecay hd torus_degree_four))

end PEPSProofs.LowCorner

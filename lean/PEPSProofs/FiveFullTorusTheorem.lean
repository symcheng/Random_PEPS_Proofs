import PEPSProofs.FiveFullObservables
import PEPSProofs.FrontierGaussianLocalBounds

/-! The conclusion of the full bond-five square-torus theorem. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs

open FrontierFive

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

noncomputable def fiveTorusResponseConstant (p : ℕ) : ℝ :=
  (2 * ((p : ℝ) / (p - 1)) + 1) * fiveFrontierDecayConstant

noncomputable def fiveTorusNormCostBound (N p : ℕ) (ε η : ℝ) : ℝ :=
  let β := fiveFrontierDecayExponent
  let K := ((p : ℝ) / (p - 1)) * fiveFrontierDecayConstant
  let e := 64 * Real.log 5 / β
  ((6 * p + 27) * (5 : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ e) *
    N * ((N : ℝ) / (ε * η)) ^ (2 * e)

/-- The same-input cross-ratio estimate, cavity estimate, deterministic norm
algorithm and joint observable guarantees on the original Gaussian law. -/
structure FiveFullTorusGuarantees (L p : ℕ)
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p] : Prop where
  response :
    ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
      let μ := gaussianGraphLaw (torusGraph L L) 5 p
      let q := gaussianGraphCrossRatio (G := torusGraph L L) (D := 5) (p := p) U v w
      let d := (torusGraph L L).dist v w
      let bound := fiveTorusResponseConstant p * (49 / 50 : ℝ) ^ ((d : ℝ) / 2)
      ((∫ x, |q x - 1| ∂μ) + ∫ x, |Real.log (q x)| ∂μ) ≤ bound ∧
        (∫ x, gaussianCavityDistance U (insert w U) v x ∂μ) ≤ bound
  norm :
    ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
      ∃ evaluate : SquareTorusRows L 5 p → Arithmetic ℝ,
        Circuit.NormEval evaluate ∧
        (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ fiveTorusNormCostBound (L * L) p ε η) ∧
        (gaussianGraphLaw (torusGraph L L) 5 p).real {x |
          |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
            ε * graphSquaredNorm (gaussianGraphRows x)} ≤ η
  observables :
    ∀ (X : Finset (TorusVertex L L)) {m : ℕ}, X.card ≤ m →
      ∀ (φ : X → Fin p → ℂ), (∀ v, ∑ s, Complex.normSq (φ v s) = 1) →
      ∀ (O : Matrix (X → Fin p) (X → Fin p) ℂ) (i j : TorusVertex L L) (hij : i ≠ j)
        (A B : Matrix (Fin p) (Fin p) ℂ), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
      let c := exteriorCut (torusGraph L L) X
      let μ := gaussianGraphLaw (torusGraph L L) 5 p
      let n := fun x ↦ projectedStateNorm (c.cutWavefunction (gaussianGraphRows x)) φ
      let q := fun x ↦ n x / observableStateNorm (c.cutWavefunction (gaussianGraphRows x))
      let e := fun x ↦ fiveTorusObservableExpectation X O (gaussianGraphRows x)
      let corr := fun x ↦ fiveConnectedCorrelation i j hij A B (gaussianGraphRows x)
      ∃ evaluate : SquareTorusRows L 5 p → Arithmetic FiveObservableOutputs,
        Circuit.ObservablesEval Circuit.rows evaluate ∧
        (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ fiveFullObservablesCostBound (L * L) p m ε η) ∧
        μ.real {x |
          let r := (evaluate (gaussianGraphRows x)).run.1
          (|r.bornProbability - q x| > ε * q x ∨ |r.projectedNorm - n x| > ε * n x) ∨
            |r.expectation - e x| > ε * ‖O‖ ∨ |r.connectedCorrelation - corr x| > ε} ≤ η

theorem fiveFullTorus_of_localSectorBounds (hp : 2 ≤ p) (hlocal : FiveFullLocalSectorEstimates L p) :
    FiveFullTorusGuarantees L p := by
  refine ⟨?_, ?_, ?_⟩
  · intro U v w hvw hv hw
    exact fiveFull_crossRatio_of_localSectorBounds (by omega) hlocal U v w hvw hv hw
  · intro ε η hε hε1 hη hη1
    exact fiveFull_norm_of_singleSite hp fiveFrontierDecayConstant_pos fiveFrontierDecayExponent_pos hε hε1 hη hη1
      torusGraph_connected (fiveFull_singleSite_of_localSectorBounds (by omega) hlocal)
  · intro X m hm φ hφ O i j hij A B hA hB ε η hε hε1 hη hη1
    exact fiveFull_observables_of_localSectorBounds (by omega) hlocal X hm φ hφ O i j hij A B hA hB hε hε1 hη hη1

omit [NeZero p] in
/-- On the original square-torus Gaussian law the local estimates follow
from actual same-input vertex deletion and the finite bond-five certificate. -/
theorem fiveFullLocalSectorEstimates (hp : 1 < p) : FiveFullLocalSectorEstimates L p := by
  intro U w _
  exact Cut.gaussian_localSectorBounds hp torus_degree_four U w

/-- Full square torus at bond dimension five, fd:thm:fivefull. -/
theorem fiveFullTorus (L p : ℕ) (hL : 3 ≤ L) (hp : 2 ≤ p) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by omega⟩
    FiveFullTorusGuarantees L p := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by omega⟩
  exact fiveFullTorus_of_localSectorBounds hp (fiveFullLocalSectorEstimates (by omega))

end PEPSProofs

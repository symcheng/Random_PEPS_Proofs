import PEPSProofs.FixedObservableUniformTheorem
import PEPSProofs.LargeBondFrontierRecursion
import PEPSProofs.UniformFrontierActual
import PEPSProofs.FiveFullTorusTheorem

/-! The full-torus observable theorem over the manuscript's complete parameter range. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped BigOperators Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

open UniformFrontier (Reference)

/-- The physical and bond dimensions in the manuscript's observable theorem. -/
def FullObservablesDimensions (p D : ℕ) : Prop :=
  (p = 2 ∧ 5 ≤ D) ∨ (p = 3 ∧ 3 ≤ D) ∨ (4 ≤ p ∧ 2 ≤ D)

private theorem FullObservablesDimensions.physical_bond {p D : ℕ} (h : FullObservablesDimensions p D) :
    2 ≤ p ∧ 2 ≤ D := by
  rcases h with h | h | h <;> omega

noncomputable def fullExteriorConstant (D m : ℕ) : ℝ :=
  (D + 1 : ℝ) ^ (2 * m) * Real.sqrt (if 5 ≤ D then 4 else 40)

def fullExteriorRate (D : ℕ) : ℚ :=
  if D = 2 then Reference.two.rate else if D = 3 then Reference.three.rate
    else if D = 4 then Reference.four.rate else if D = 5 then 49 / 50 else LargeBondFrontier.rate

noncomputable def fullExteriorExponent (D : ℕ) : ℝ :=
  -Real.log (fullExteriorRate D : ℝ) / 2

theorem fullExteriorConstant_pos (D m : ℕ) : 0 < fullExteriorConstant D m := by
  unfold fullExteriorConstant
  split <;> positivity

theorem fullExteriorExponent_pos (D : ℕ) : 0 < fullExteriorExponent D := by
  unfold fullExteriorExponent fullExteriorRate
  split <;> try split <;> try split <;> try split
  all_goals
    apply div_pos _ (by norm_num)
    apply neg_pos.mpr (Real.log_neg _ _)
    all_goals norm_num [Reference.rate, LargeBondFrontier.rate]

section Locality

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Apply the actual Gaussian deletion bounds in each dimension. -/
theorem fullObservables_fixedExteriorDecay {D p : ℕ} (hDims : FullObservablesDimensions p D)
    (hdegree : ∀ v, G.degree v = 4) (m : ℕ) :
    FixedExteriorDecay G D p m (fullExteriorConstant D m) (fullExteriorExponent D) := by
  obtain ⟨hp, hD⟩ := hDims.physical_bond
  let _ : NeZero D := ⟨by omega⟩
  by_cases hhigh : 6 ≤ D
  · have hρ : 0 < (LargeBondFrontier.rate : ℝ) := by norm_num [LargeBondFrontier.rate]
    have h := fixedExteriorDecay_of_gaussianSectorDecay (D := D) (p := p) (by omega) hdegree m
      (by norm_num : 0 ≤ (4 : ℝ)) hρ
      (fun U w t c _ hfar ↦ LargeBondFrontier.gaussianErrorMean_le hhigh hp hdegree U w t c hfar)
    simpa [fullExteriorConstant, fullExteriorExponent, fullExteriorRate, show 5 ≤ D by omega, show D ≠ 2 by omega,
      show D ≠ 3 by omega, show D ≠ 4 by omega, show D ≠ 5 by omega] using h
  interval_cases D
  · have hp₄ : Reference.two.physical ≤ p := by
      rcases hDims with h | h | h <;> simp [Reference.physical] <;> omega
    simpa [fullExteriorConstant, fullExteriorExponent, fullExteriorRate, Reference.bond] using
      (Reference.two.actualFixedExteriorDecay hp₄ hdegree m)
  · have hp₃ : Reference.three.physical ≤ p := by
      rcases hDims with h | h | h <;> simp [Reference.physical] <;> omega
    simpa [fullExteriorConstant, fullExteriorExponent, fullExteriorRate, Reference.bond] using
      (Reference.three.actualFixedExteriorDecay hp₃ hdegree m)
  · have hp₃ : Reference.four.physical ≤ p := by
      rcases hDims with h | h | h <;> simp [Reference.physical] <;> omega
    simpa [fullExteriorConstant, fullExteriorExponent, fullExteriorRate, Reference.bond] using
      (Reference.four.actualFixedExteriorDecay hp₃ hdegree m)
  · have h := fixedExteriorDecay_of_gaussianSectorDecay (D := 5) (p := p) (by omega) hdegree m
      (by norm_num : 0 ≤ (4 : ℝ)) (by norm_num : (0 : ℝ) < (49 / 50 : ℚ)) (fun U w t c _ hfar ↦ by
        have hr := Cut.projected_frontier_decay hdegree w _
          (Cut.gaussian_localSectorBounds (p := p) (by omega) hdegree U w) t c hfar
        have hw : (c.frontierWeight : ℝ) ≤ 1 := by exact_mod_cast c.frontierWeight_le_one
        have hrate : 0 ≤ Cut.squaredRate := by norm_num [Cut.squaredRate]
        have hC : 4 * (c.frontierWeight : ℝ) ≤ 4 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 4)
        simpa [Cut.observedErrorMean, Cut.squaredRate] using
          hr.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hrate t)))
    simpa [fullExteriorConstant, fullExteriorExponent, fullExteriorRate] using h

end Locality

/-- Local observables and connected correlations on the full torus, `ext:thm:fullobservables`. -/
theorem fullObservables {L D p : ℕ} (hL : 3 ≤ L) (hDims : FullObservablesDimensions p D)
    {m : ℕ} (hmPos : 1 ≤ m)
    (X : Finset (TorusVertex L L)) (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (hHermO : O.IsHermitian) (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hHermA : A.IsHermitian) (hHermB : B.IsHermitian) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by have h := hDims.physical_bond; omega⟩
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
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ uniformObservablesCostBound (L * L) D p m
        (fullExteriorConstant D (max m 2)) (fullExteriorExponent D) ε η) ∧
      μ.real {x |
        let r := (evaluate (gaussianGraphRows x)).run.1
        (|r.bornProbability - q x| > ε * q x ∨ |r.projectedNorm - n x| > ε * n x) ∨
          ‖(r.expectation : ℂ) - e x‖ > ε * ‖O‖ ∨ ‖(r.connectedCorrelation : ℂ) - corr x‖ > ε} ≤ η := by
  have ⟨hp, hD⟩ := hDims.physical_bond
  let _ : NeZero L := ⟨by omega⟩
  let _ : Fact (1 < L) := ⟨by omega⟩
  let _ : Fact (2 < L) := ⟨by omega⟩
  let _ : NeZero p := ⟨by omega⟩
  exact fullObservables_of_exteriorDecay hp hD hmPos (fullExteriorConstant_pos D (max m 2))
    (fullExteriorExponent_pos D) (fullObservables_fixedExteriorDecay hDims torus_degree_four (max m 2))
    X hm φ hφ O hHermO i j hij A B hHermA hHermB hA hB hε hε1 hη hη1

end PEPSProofs.FrontierFive

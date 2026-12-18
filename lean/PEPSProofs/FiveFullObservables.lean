import PEPSProofs.CircuitObservable
import PEPSProofs.FiveFullProjectedNorm
import PEPSProofs.FiveFullCorrelation

/-! The joint bounded-support observable guarantee on the bond-five Gaussian
torus, conditional on the local sector estimates. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

/-- Four outputs from the prescribed projector, observable, and pair of sites. -/
structure FiveObservableOutputs where
  bornProbability : ℝ
  projectedNorm : ℝ
  expectation : ℝ
  connectedCorrelation : ℝ

/-- Run the three counted estimators on one input. Collecting their outputs
incurs no arithmetic cost. -/
noncomputable def fiveFullObservablesEstimate (projector : Arithmetic (ℝ × ℝ))
    (observable correlation : Arithmetic ℝ) : Arithmetic FiveObservableOutputs := do
  let (q, n) ← projector
  let e ← observable
  let c ← correlation
  pure ⟨q, n, e, c⟩

theorem fiveFullObservablesEstimate_run (projector : Arithmetic (ℝ × ℝ))
    (observable correlation : Arithmetic ℝ) :
    let proj := projector.run
    let obs := observable.run
    let corr := correlation.run
    (fiveFullObservablesEstimate projector observable correlation).run =
      (⟨proj.1.1, proj.1.2, obs.1, corr.1⟩,
        Multiplicative.ofAdd (proj.2.toAdd + obs.2.toAdd + corr.2.toAdd)) := by
  intro proj obs corr
  simp only [fiveFullObservablesEstimate, run_bind, run_pure, proj, obs, corr]
  apply Prod.ext
  · rfl
  · change proj.2.toAdd + (obs.2.toAdd + (corr.2.toAdd + 0)) =
      proj.2.toAdd + obs.2.toAdd + corr.2.toAdd
    omega

end PEPSProofs.FrontierFive

namespace PEPSProofs.Circuit

open FrontierFive

variable {Ω : Type} {Γ : Set (Wire Ω)}

/-- The same input and a single counter govern all four outputs. -/
def ObservablesEval (Γ : Set (Wire Ω)) (E : Ω → Arithmetic FiveObservableOutputs) : Prop :=
  ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧ Builds Γ k
    {fun x ↦ ((E x).run.1.bornProbability : ℂ),
     fun x ↦ ((E x).run.1.projectedNorm : ℂ),
     fun x ↦ ((E x).run.1.expectation : ℂ),
     fun x ↦ ((E x).run.1.connectedCorrelation : ℂ)}

theorem joint {P : Ω → Arithmetic (ℝ × ℝ)} {O C : Ω → Arithmetic ℝ}
    (hP : PairEval Γ P) (hO : RealEval Γ O) (hC : RealEval Γ C) :
    ObservablesEval Γ (fun x ↦ fiveFullObservablesEstimate (P x) (O x) (C x)) := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨o, ho, hO⟩ := hO
  obtain ⟨c, hc, hC⟩ := hC
  refine ⟨p + o + c, ?_, ?_⟩
  · intro x
    simp only [fiveFullObservablesEstimate_run, hp, ho, hc]
    rfl
  · simp only [fiveFullObservablesEstimate_run]
    apply ((hP.both hO).both hC).outputs
    simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto

end PEPSProofs.Circuit

namespace PEPSProofs.FrontierFive

/-- Sum of the projector and projected-norm cost, the bounded-support
expectation cost, and the two-site correlation cost. All powers of problem
size and inverse tolerances have exponents independent of those inputs. -/
noncomputable def fiveFullObservablesCostBound (N p m : ℕ) (ε η : ℝ) : ℝ :=
  let δ := η / 3
  let base := 6 * (N : ℝ) / (ε * δ)
  let a := 16 * m
  let b := 24 * m + 8
  let βq := 2 * (1 / 400 : ℝ)
  let exponentQ := 2 * a * Real.log 5 / βq
  let exponentZ := 64 * Real.log 5 / fiveFrontierDecayExponent
  let Cq := (3 * p * m + 6 * p + 21) * (5 : ℝ) ^ (a + b) *
    prefixRadiusFactor (2 * fiveFixedReadoutConstant p m) βq ^ exponentQ
  let Cz := (6 * p + 27) * (5 : ℝ) ^ (64 : ℕ) *
    prefixRadiusFactor (((p : ℝ) / (p - 1)) * fiveFrontierDecayConstant)
      fiveFrontierDecayExponent ^ exponentZ
  (Cq * base ^ exponentQ + Cz * N * base ^ (2 * exponentZ) + 1) +
    fiveObservableCostBound N p m ε δ +
    ((p : ℝ) ^ 4 + 3 * fiveObservableCostBound N p 2 (ε / 4) (δ / 3) + 2)

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

set_option maxHeartbeats 1200000 in
/-- The bond-five part of ext:thm:fullobservables, conditional on the local
sector estimates. The data are prescribed before the original Gaussian
sample. All four errors are controlled on the same event. -/
theorem fiveFull_observables_of_localSectorBounds (hp : 1 < p)
    (hlocal : FiveFullLocalSectorEstimates L p) (X : Finset (TorusVertex L L))
    {m : ℕ} (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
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
          |r.expectation - e x| > ε * ‖O‖ ∨ |r.connectedCorrelation - corr x| > ε} ≤ η := by
  intro cut μ n q e corr
  let δ := η / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨projEval, hProjCircuit, hProjCount, hProjProb⟩ :=
    fiveFull_projectedNorm_of_localSectorBounds hp hlocal X hm φ hφ hε hε1 hδ hδ1
  let obsEval := fiveObservableEstimate X (m := m) O ε δ
  let corrEval := fiveCorrelationEstimate i j hij A B ε δ
  let evaluate (T : SquareTorusRows L 5 p) :=
    fiveFullObservablesEstimate (projEval T) (obsEval T) (corrEval T)
  have hJoint := Circuit.joint hProjCircuit
    (Circuit.fiveObservable X (m := m) O ε δ)
    (Circuit.fiveCorrelation i j hij A B ε δ)
  refine ⟨evaluate, hJoint, ?_, ?_⟩
  · intro T
    have hObs := fiveObservableEstimate_count X hm O hε hε1.le hδ hδ1.le T
    have hCorr := fiveCorrelationEstimate_count i j hij A B hε hε1.le hδ hδ1.le T
    have hN : Fintype.card (TorusVertex L L) = L * L := by simp [TorusVertex]
    rw [hN] at hObs hCorr
    have hRun := fiveFullObservablesEstimate_run (projEval T) (obsEval T) (corrEval T)
    dsimp only at hRun
    simp only [evaluate, hRun]
    change (((projEval T).run.2.toAdd + (obsEval T).run.2.toAdd + (corrEval T).run.2.toAdd : ℕ) : ℝ) ≤ _
    push_cast
    exact add_le_add (add_le_add (hProjCount T) hObs) hCorr
  · let S := gaussianGraphSamples (torusGraph L L) 5 p
    let BP : Set S := {x |
      |(projEval (gaussianGraphRows x)).run.1.1 - q x| > ε * q x ∨
      |(projEval (gaussianGraphRows x)).run.1.2 - n x| > ε * n x}
    let BO : Set S := {x | |(obsEval (gaussianGraphRows x)).run.1 - e x| > ε * ‖O‖}
    let BC : Set S := {x | |(corrEval (gaussianGraphRows x)).run.1 - corr x| > ε}
    have hO : μ.real BO ≤ δ := fiveObservableEstimate_probability hp hlocal X hm O hε hδ
    have hC : μ.real BC ≤ δ := fiveCorrelationEstimate_probability hp hlocal i j hij A B hA hB hε hε1.le hδ
    refine (measureReal_mono (s₂ := BP ∪ (BO ∪ BC)) ?_).trans ?_
    · intro x hx
      have hRun := fiveFullObservablesEstimate_run
        (projEval (gaussianGraphRows x)) (obsEval (gaussianGraphRows x)) (corrEval (gaussianGraphRows x))
      dsimp only at hRun
      change (|(evaluate (gaussianGraphRows x)).run.1.bornProbability - q x| > ε * q x ∨
        |(evaluate (gaussianGraphRows x)).run.1.projectedNorm - n x| > ε * n x) ∨
        |(evaluate (gaussianGraphRows x)).run.1.expectation - e x| > ε * ‖O‖ ∨
        |(evaluate (gaussianGraphRows x)).run.1.connectedCorrelation - corr x| > ε at hx
      simp only [evaluate, hRun] at hx
      exact hx
    · calc
        μ.real (BP ∪ (BO ∪ BC)) ≤ μ.real BP + μ.real (BO ∪ BC) := measureReal_union_le _ _
        _ ≤ μ.real BP + (μ.real BO + μ.real BC) := add_le_add le_rfl (measureReal_union_le _ _)
        _ ≤ δ + (δ + δ) := add_le_add hProjProb (add_le_add hO hC)
        _ = η := by dsimp only [δ]; ring

end PEPSProofs.FrontierFive

import PEPSProofs.CircuitPair
import PEPSProofs.FixedObservableUniformNorm

/-! Joint Born probability and projected norm for arbitrary bond dimension. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)

namespace PEPSProofs.FrontierFive

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Return the Born estimate and its product with the estimated full squared
norm. The product costs one arithmetic operation. -/
noncomputable def torusProjectedNormEstimate (KLog βLog : ℝ) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (ε η : ℝ) (normEstimate : SquareTorusRows L D p → Arithmetic ℝ)
    (A : SquareTorusRows L D p) : Arithmetic (ℝ × ℝ) := do
  let q ← torusProjectorEstimate KLog βLog X φ (ε / 3) (η / 2) A
  let z ← normEstimate A
  WriterT.mk ((q, q * z), Multiplicative.ofAdd 1)

theorem torusProjectedNormEstimate_run (KLog βLog : ℝ) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (ε η : ℝ) (normEstimate : SquareTorusRows L D p → Arithmetic ℝ)
    (A : SquareTorusRows L D p) :
    let q := (torusProjectorEstimate KLog βLog X φ (ε / 3) (η / 2) A).run
    let z := (normEstimate A).run
    (torusProjectedNormEstimate KLog βLog X φ ε η normEstimate A).run =
      ((q.1, q.1 * z.1), Multiplicative.ofAdd (q.2.toAdd + z.2.toAdd + 1)) := by
  intro q z
  simp only [torusProjectedNormEstimate, run_bind, WriterT.run_mk, q, z]
  apply Prod.ext rfl
  change _ + (_ + 1) = _ + _ + 1
  omega

omit [Fact (2 < L)] in
theorem gaussianGraph_squaredNorm_ae_pos (hp : 1 < p) (hD : D ≠ 0) :
    ∀ᵐ x ∂gaussianGraphLaw (torusGraph L L) D p, 0 < graphSquaredNorm (gaussianGraphRows x) := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := torusGraph L L) (D := D)
    hD hp] with x hx
  rw [graphSquaredNorm_eq_partialContraction _ (NeZero.ne p) hD]
  exact mul_pos (by have hp' := NeZero.pos p; positivity) (hx Finset.univ)

set_option maxHeartbeats 1200000 in
/-- The two outputs of the same deterministic evaluator are simultaneously
relatively accurate with failure probability at most η. Its polynomial
arithmetic bound has constants depending on the fixed parameters p and m. -/
theorem projectedNorm_of_exteriorDecay (hp : 1 < p) (hD : 2 ≤ D) {m : ℕ} (hm' : 1 ≤ m)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p m C β) (X : Finset (TorusVertex L L))
    (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
    let N := L * L
    let KLog := 2 * fixedReadoutConstant D p m C
    let βLog := β / 4
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let n := fun x ↦ projectedStateNorm (c.cutWavefunction (gaussianGraphRows x)) φ
    let q := fun x ↦ n x / observableStateNorm (c.cutWavefunction (gaussianGraphRows x))
    ∃ evaluate : SquareTorusRows L D p → Arithmetic (ℝ × ℝ),
      Circuit.PairEval Circuit.rows evaluate ∧
      (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤
        torusProjectorCostBound N D p m KLog βLog (ε / 3) (η / 2) +
          uniformNormCostBound N D p C β (ε / 3) (η / 2) + 1) ∧
      μ.real {x |
        |(evaluate (gaussianGraphRows x)).run.1.1 - q x| > ε * q x ∨
        |(evaluate (gaussianGraphRows x)).run.1.2 - n x| > ε * n x} ≤ η := by
  classical
  intro N KLog βLog c μ n q
  have hD' : D ≠ 0 := by omega
  have hε' : 0 < ε / 3 := by positivity
  have hε'1 : ε / 3 < 1 := by linarith
  have hη' : 0 < η / 2 := by positivity
  have hη'1 : η / 2 < 1 := by linarith
  obtain ⟨zEst, hzCircuit, hZcount, hZprob⟩ := norm_of_exteriorDecay hD (by omega : 2 ≤ p) hm'
    hC hβ hε' hε'1 hη' hη'1 hlocal
  let evaluate := torusProjectedNormEstimate KLog βLog X φ ε η zEst
  have hN : Fintype.card (TorusVertex L L) = N := by simp [TorusVertex, N]
  have hK : 0 < KLog := mul_pos (by norm_num) (fixedReadoutConstant_pos D p m hC)
  have hβLog : 0 < βLog := by dsimp only [βLog]; positivity
  have hQ := Circuit.projectorEval hD' X φ
    (prefixRadius (Fintype.card (TorusVertex L L)) KLog (2 * βLog) (ε / 3) (η / 2))
  have hpair := Circuit.paired hQ hzCircuit.2 evaluate
    (torusProjectedNormEstimate_run KLog βLog X φ ε η zEst)
  refine ⟨evaluate, hpair, ?_, ?_⟩
  · intro A
    have hQcount := torusProjectorEstimate_count hD hK hβLog X hm φ hε' hε'1.le hη' hη'1.le A
    rw [hN] at hQcount
    have hZ := hZcount A
    have hRun := torusProjectedNormEstimate_run KLog βLog X φ ε η zEst A
    dsimp only at hRun
    simp only [evaluate, hRun]
    change ((((torusProjectorEstimate KLog βLog X φ (ε / 3) (η / 2) A).run.2.toAdd +
      (zEst A).run.2.toAdd + 1 : ℕ) : ℝ)) ≤ _
    simp only [Nat.cast_add, Nat.cast_one]
    exact add_le_add (add_le_add hQcount hZ) le_rfl
  · let z (x : gaussianGraphSamples (torusGraph L L) D p) := graphSquaredNorm (gaussianGraphRows x)
    let Q (x : gaussianGraphSamples (torusGraph L L) D p) :=
      (torusProjectorEstimate KLog βLog X φ (ε / 3) (η / 2) (gaussianGraphRows x)).run.1
    let Z (x : gaussianGraphSamples (torusGraph L L) D p) := (zEst (gaussianGraphRows x)).run.1
    let BQ := {x | |Q x - q x| > (ε / 3) * q x}
    let BZ := {x | |Z x - z x| > (ε / 3) * z x}
    let B := {x |
      |(evaluate (gaussianGraphRows x)).run.1.1 - q x| > ε * q x ∨
      |(evaluate (gaussianGraphRows x)).run.1.2 - n x| > ε * n x}
    have hQprob : μ.real BQ ≤ η / 2 :=
      torusProjectorEstimate_probability_of_exteriorDecay hp hD' hC hβ hlocal X hm φ hφ hε' hη'
    have hPos : ∀ᵐ x ∂μ, 0 < z x := gaussianGraph_squaredNorm_ae_pos hp hD'
    have hInclusion : B ≤ᵐ[μ] BQ ∪ BZ := by
      filter_upwards [hPos] with x hz
      intro hx
      by_contra hOutside
      have hqGood : |Q x - q x| ≤ (ε / 3) * q x :=
        le_of_not_gt fun h ↦ hOutside (Or.inl h)
      have hzGood : |Z x - z x| ≤ (ε / 3) * z x :=
        le_of_not_gt fun h ↦ hOutside (Or.inr h)
      have hn : 0 ≤ n x := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      have hq : q x = n x / z x := by
        dsimp only [q, z]
        rw [c.observableStateNorm_cutWavefunction]
      have hqNonneg : 0 ≤ q x := hq ▸ div_nonneg hn hz.le
      have hproduct : q x * z x = n x := by rw [hq, div_mul_cancel₀ _ hz.ne']
      have hErr := projectedNorm_relative_error hqNonneg hz.le hε.le hε1.le hqGood hzGood
      rw [hproduct] at hErr
      have hRun := torusProjectedNormEstimate_run KLog βLog X φ ε η zEst (gaussianGraphRows x)
      have hValues : (evaluate (gaussianGraphRows x)).run.1 = (Q x, Q x * Z x) := congrArg Prod.fst hRun
      change |(evaluate (gaussianGraphRows x)).run.1.1 - q x| > ε * q x ∨
        |(evaluate (gaussianGraphRows x)).run.1.2 - n x| > ε * n x at hx
      rw [hValues] at hx
      exact hx.elim (fun h ↦ (not_lt_of_ge (hqGood.trans
        (mul_le_mul_of_nonneg_right (by linarith) hqNonneg))) h) (not_lt_of_ge hErr)
    change μ.real B ≤ η
    calc
      μ.real B ≤ μ.real (BQ ∪ BZ) :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hInclusion)
      _ ≤ μ.real BQ + μ.real BZ := measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hQprob hZprob
      _ = η := by ring

end PEPSProofs.FrontierFive

import PEPSProofs.FiveFullObservable

/-! A counted product-projector expansion at arbitrary bond dimension. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

noncomputable def torusObservableEstimate (KLog βLog : ℝ) (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) (A : SquareTorusRows L D p) : Arithmetic ℝ := do
  let K : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let coeff ← TorusArithmetic.materialize fun j : I =>
    WriterT.mk (productProjectorWeight O j, Multiplicative.ofAdd (X.card + 1))
  let q ← TorusArithmetic.materialize fun j : I => do
    let x ← torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / K) (η / K) A
    pure (x : ℂ)
  let order := Fintype.equivFin I
  let v ← TorusArithmetic.dot (fun j => coeff (order.symm j)) (fun j => q (order.symm j))
  pure v.re

theorem torusObservableEstimate_run (hD : D ≠ 0) (KLog βLog : ℝ) (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) (A : SquareTorusRows L D p) :
    let K : ℝ := outcomeCap p m
    let I := ProductProjectorIndex X p
    let q := fun j : I ↦
      (torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / K) (η / K) A).run.1
    let r := prefixRadius (Fintype.card (TorusVertex L L)) KLog (2 * βLog) (ε / K) (η / K)
    let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r D p else 0
    (torusObservableEstimate KLog βLog X (m := m) O ε η A).run =
      (observableEstimate O q, Multiplicative.ofAdd (Fintype.card I * (X.card + 3 + k))) := by
  classical
  intro K I q r k
  let M := fun j : I ↦ torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / K) (η / K) A
  let coeff := productProjectorWeight O
  have hM (j : I) : (M j).run = (q j, Multiplicative.ofAdd k) :=
    Prod.ext rfl (torusProjectorEstimateAtRadius_exact_cost hD X (productProjectorVectors j) r A)
  have hcoeff := TorusArithmetic.run_materialize
    (fun j : I ↦ WriterT.mk (coeff j, Multiplicative.ofAdd (X.card + 1))) coeff
    (k := X.card + 1) (fun _ ↦ rfl)
  have hread := TorusArithmetic.run_materialize
    (fun j : I ↦ M j >>= fun v => pure (v : ℂ)) (fun j ↦ (q j : ℂ)) (k := k)
    (fun j ↦ by rw [run_bind, hM, run_pure]; rfl)
  unfold torusObservableEstimate
  dsimp only
  rw [run_bind, hcoeff, run_bind, hread, run_bind, TorusArithmetic.run_dot, run_pure]
  apply Prod.ext
  · let e := Fintype.equivFin I
    have he := e.symm.sum_comp (fun j ↦ coeff j * (q j : ℂ))
    change (∑ i : Fin (Fintype.card I), coeff (e.symm i) * (q (e.symm i) : ℂ)).re = observableEstimate O q
    rw [he, observableEstimate, Complex.re_sum]
  · change Multiplicative.ofAdd (Fintype.card I * (X.card + 1) +
       (Fintype.card I * k + (2 * Fintype.card I + 0))) =
      Multiplicative.ofAdd (Fintype.card I * (X.card + 3 + k))
    congr 1
    ring

theorem torusObservableEstimate_probability (hp : 1 < p) (hD : D ≠ 0)
    {m : ℕ} {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p m C β) (X : Finset (TorusVertex L L)) (hm : X.card ≤ m)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let E := fun x ↦ (normalizedObservableExpectation (c.cutWavefunction (gaussianGraphRows x)) O).re
    let KLog := 2 * fixedReadoutConstant D p m C
    let βLog := β / 4
    μ.real {x | |(torusObservableEstimate KLog βLog X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| >
      ε * ‖O‖} ≤ η := by
  classical
  intro c μ E KLog βLog
  let K : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let Z := gaussianGraphSamples (torusGraph L L) D p
  let psi (x : Z) := c.cutWavefunction (gaussianGraphRows x)
  let q (x : Z) (j : I) := projectedStateNorm (psi x) (productProjectorVectors j) / observableStateNorm (psi x)
  let est (x : Z) (j : I) :=
    (torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / K) (η / K) (gaussianGraphRows x)).run.1
  let bad (j : I) : Set Z := {x | |est x j - q x j| > (ε / K) * q x j}
  have hK : 0 < K := outcomeCap_pos p m
  have hcard : (Fintype.card I : ℝ) ≤ K := by
    change (Fintype.card (ProductProjectorIndex X p) : ℝ) ≤ (outcomeCap p m : ℝ)
    exact_mod_cast (card_productProjectorIndex_le (X := X) (p := p) (m := m) (by omega) (by simpa using hm))
  have hOne (x : Z) : ∀ j, 0 ≤ q x j := fun j ↦
    div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hbad (j : I) : μ.real (bad j) ≤ η / K :=
    torusProjectorEstimate_probability_of_exteriorDecay hp hD hC hβ hlocal X hm _ (productProjectorVectors_unit j)
      (div_pos hε hK) (div_pos hη hK)
  have hsubset : {x | |(torusObservableEstimate KLog βLog X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| >
      ε * ‖O‖} ⊆ ⋃ j, bad j := by
    intro x hx
    by_contra hn
    have hs (j : I) : |est x j - q x j| ≤ (ε / K) * q x j :=
      le_of_not_gt (fun hj => hn (Set.mem_iUnion.mpr ⟨j, hj⟩))
    have hK' : (0 : ℝ) < ((4 * p ^ 2) ^ Fintype.card X : ℕ) := by
      have hp' := NeZero.pos p
      positivity
    have hcard' : (((4 * p ^ 2) ^ Fintype.card X : ℕ) : ℝ) ≤ K := by
      simpa only [I, card_productProjectorIndex] using hcard
    have hgood := observableEstimate_projectedStateNorm_inputs (psi x) O (est x) (by omega) hε.le
      (fun j => (hs j).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hε.le hK' hcard') (hOne x j)))
    have hEq := congrArg Prod.fst (torusObservableEstimate_run (m := m) hD KLog βLog X O ε η (gaussianGraphRows x))
    change ε * ‖O‖ < |(torusObservableEstimate KLog βLog X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| at hx
    have hEq' : (torusObservableEstimate KLog βLog X (m := m) O ε η (gaussianGraphRows x)).run.1 =
      observableEstimate O (est x) := hEq
    rw [hEq'] at hx
    exact (not_lt_of_ge hgood) hx
  refine (measureReal_mono hsubset).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  calc
    _ ≤ ∑ _j : I, η / K := Finset.sum_le_sum fun j _ ↦ hbad j
    _ = (Fintype.card I : ℝ) * (η / K) := by simp
    _ ≤ K * (η / K) := mul_le_mul_of_nonneg_right hcard (div_nonneg hη.le hK.le)
    _ = η := by field_simp

noncomputable def torusObservableCostBound (N D p m : ℕ) (KLog βLog ε η : ℝ) : ℝ :=
  let M : ℝ := outcomeCap p m
  M * ((m : ℝ) + 3 + torusProjectorCostBound N D p m KLog βLog (ε / M) (η / M))

theorem torusObservableEstimate_count (hD : 2 ≤ D) {KLog βLog : ℝ} (hKLog : 0 < KLog)
    (hβLog : 0 < βLog) (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (A : SquareTorusRows L D p) :
    ((torusObservableEstimate KLog βLog X (m := m) O ε η A).run.2.toAdd : ℝ) ≤
      torusObservableCostBound (Fintype.card (TorusVertex L L)) D p m KLog βLog ε η := by
  classical
  let N := Fintype.card (TorusVertex L L)
  let M : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let r := prefixRadius N KLog (2 * βLog) (ε / M) (η / M)
  let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r D p else 0
  have hM : 0 < M := outcomeCap_pos p m
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ (outcomeCap p m : ℝ)
    have hM' : (0 : ℝ) < (outcomeCap p m : ℝ) := hM
    have hNat : 0 < outcomeCap p m := by exact_mod_cast hM'
    exact_mod_cast (Nat.one_le_of_lt hNat)
  have hs (u : ℝ) (hu : u ≤ 1) : u / M ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hu.trans hM1)
  let j : I := default
  have hCount := torusProjectorEstimate_count hD hKLog hβLog X hm (productProjectorVectors j)
    (div_pos hε hM) (hs ε hε1) (div_pos hη hM) (hs η hη1) A
  have hD' : D ≠ 0 := by omega
  have hk : (torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / M) (η / M) A).run.2 =
      Multiplicative.ofAdd k := torusProjectorEstimateAtRadius_exact_cost hD' X (productProjectorVectors j) r A
  rw [hk] at hCount
  change (k : ℝ) ≤ _ at hCount
  have hcard : (Fintype.card I : ℝ) ≤ M := by
    change (Fintype.card (ProductProjectorIndex X p) : ℝ) ≤ (outcomeCap p m : ℝ)
    exact_mod_cast (card_productProjectorIndex_le (X := X) (p := p) (m := m) (NeZero.pos p)
      (by simpa using hm))
  have hXm : (X.card : ℝ) ≤ m := by exact_mod_cast hm
  rw [torusObservableEstimate_run hD']
  unfold torusObservableCostBound
  change (↑(Fintype.card I * (X.card + 3 + k)) : ℝ) ≤ _
  push_cast
  gcongr

end PEPSProofs.FrontierFive

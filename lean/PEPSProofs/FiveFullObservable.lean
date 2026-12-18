import PEPSProofs.FiveFullProjector

/-! A finite family of counted projector estimates for one local observable. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

def outcomeCap (p m : ℕ) : ℕ := (4 * p ^ 2) ^ m

theorem outcomeCap_pos (p m : ℕ) [NeZero p] : 0 < (outcomeCap p m : ℝ) := by
  have hp := NeZero.pos p
  unfold outcomeCap
  positivity

noncomputable def fiveObservableEstimate (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) (A : SquareTorusRows L 5 p) : Arithmetic ℝ := do
  let K : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let coeff ← TorusArithmetic.materialize fun j : I =>
    WriterT.mk (productProjectorWeight O j, Multiplicative.ofAdd (X.card + 1))
  let q ← TorusArithmetic.materialize fun j : I => do
    let x ← fiveProjectorEstimate X (m := m) (productProjectorVectors j) (ε / K) (η / K) A
    pure (x : ℂ)
  let order := Fintype.equivFin I
  let v ← TorusArithmetic.dot (fun j => coeff (order.symm j)) (fun j => q (order.symm j))
  pure v.re

private theorem fiveProjectorEstimate_exact_cost (X : Finset (TorusVertex L L)) {m : ℕ}
    (φ : X → Fin p → ℂ) (ε η : ℝ) (A : SquareTorusRows L 5 p) :
    let r := fiveFixedReadoutRadius (Fintype.card (TorusVertex L L)) p m ε η
    let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r 5 p else 0
    (fiveProjectorEstimate X (m := m) φ ε η A).run.2 = Multiplicative.ofAdd k := by
  classical
  intro r k
  unfold fiveProjectorEstimate torusProjectorEstimateAtRadius
  dsimp only
  split
  · rename_i hX
    rw [TorusArithmetic.run_fixedClusterBornArithmetic (exteriorCut (torusGraph L L) X) hX r A φ
      (torusMultiBall X r \ X) Finset.sdiff_subset (by decide : 5 ≠ 0)]
    simp [k, hX, exteriorCut]
  · rename_i hX
    rw [run_pure]
    simp [k, hX]

theorem fiveObservableEstimate_run (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) (A : SquareTorusRows L 5 p) :
    let K : ℝ := outcomeCap p m
    let I := ProductProjectorIndex X p
    let q := fun j : I ↦
      (fiveProjectorEstimate X (m := m) (productProjectorVectors j) (ε / K) (η / K) A).run.1
    let r := fiveFixedReadoutRadius (Fintype.card (TorusVertex L L)) p m (ε / K) (η / K)
    let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r 5 p else 0
    (fiveObservableEstimate X (m := m) O ε η A).run =
      (observableEstimate O q, Multiplicative.ofAdd (Fintype.card I * (X.card + 3 + k))) := by
  classical
  intro K I q r k
  let M := fun j : I ↦ fiveProjectorEstimate X (m := m) (productProjectorVectors j) (ε / K) (η / K) A
  let coeff := productProjectorWeight O
  have hM (j : I) : (M j).run = (q j, Multiplicative.ofAdd k) :=
    Prod.ext rfl (fiveProjectorEstimate_exact_cost X (productProjectorVectors j) (ε / K) (η / K) A)
  have hcoeff := TorusArithmetic.run_materialize
    (fun j : I ↦ WriterT.mk (coeff j, Multiplicative.ofAdd (X.card + 1))) coeff
    (k := X.card + 1) (fun _ ↦ rfl)
  have hread := TorusArithmetic.run_materialize
    (fun j : I ↦ M j >>= fun v => pure (v : ℂ)) (fun j ↦ (q j : ℂ)) (k := k)
    (fun j ↦ by rw [run_bind, hM, run_pure]; rfl)
  unfold fiveObservableEstimate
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

theorem fiveObservableEstimate_probability (hp : 1 < p) (hlocal : FiveFullLocalSectorEstimates L p)
    (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) 5 p
    let E := fun x ↦ (normalizedObservableExpectation (c.cutWavefunction (gaussianGraphRows x)) O).re
    μ.real {x | |(fiveObservableEstimate X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| >
      ε * ‖O‖} ≤ η := by
  classical
  intro c μ E
  let K : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let Z := gaussianGraphSamples (torusGraph L L) 5 p
  let psi (x : Z) := c.cutWavefunction (gaussianGraphRows x)
  let q (x : Z) (j : I) := projectedStateNorm (psi x) (productProjectorVectors j) / observableStateNorm (psi x)
  let est (x : Z) (j : I) :=
    (fiveProjectorEstimate X (m := m) (productProjectorVectors j) (ε / K) (η / K) (gaussianGraphRows x)).run.1
  let bad (j : I) : Set Z := {x | |est x j - q x j| > (ε / K) * q x j}
  have hK : 0 < K := outcomeCap_pos p m
  have hcard : (Fintype.card I : ℝ) ≤ K := by
    change (Fintype.card (ProductProjectorIndex X p) : ℝ) ≤ (outcomeCap p m : ℝ)
    exact_mod_cast (card_productProjectorIndex_le (X := X) (p := p) (m := m) (by omega) (by simpa using hm))
  have hOne (x : Z) : ∀ j, 0 ≤ q x j := fun j ↦
    div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hbad (j : I) : μ.real (bad j) ≤ η / K :=
    fiveProjectorEstimate_probability hp hlocal X hm _ (productProjectorVectors_unit j)
      (div_pos hε hK) (div_pos hη hK)
  have hsubset : {x | |(fiveObservableEstimate X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| >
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
    have hEq := congrArg Prod.fst (fiveObservableEstimate_run (m := m) X O ε η (gaussianGraphRows x))
    change ε * ‖O‖ < |(fiveObservableEstimate X (m := m) O ε η (gaussianGraphRows x)).run.1 - E x| at hx
    have hEq' : (fiveObservableEstimate X (m := m) O ε η (gaussianGraphRows x)).run.1 =
      observableEstimate O (est x) := hEq
    rw [hEq'] at hx
    exact (not_lt_of_ge hgood) hx
  refine (measureReal_mono hsubset).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  calc
    _ ≤ ∑ _j : I, η / K := Finset.sum_le_sum fun j _ ↦ hbad j
    _ = (Fintype.card I : ℝ) * (η / K) := by simp
    _ ≤ K * (η / K) := mul_le_mul_of_nonneg_right hcard (div_nonneg hη.le hK.le)
    _ = η := by field_simp

noncomputable def fiveObservableCostBound (N p m : ℕ) (ε η : ℝ) : ℝ :=
  let M : ℝ := outcomeCap p m
  let K := 2 * fiveFixedReadoutConstant p m
  let β := 2 * (1 / 400 : ℝ)
  let a := 16 * m
  let b := 24 * m + 8
  let e := 2 * a * Real.log 5 / β
  let C := (3 * p * m + 6 * p + 21) * (5 : ℝ) ^ (a + b) * prefixRadiusFactor K β ^ e
  M * ((m : ℝ) + 3 + C * ((N : ℝ) / ((ε / M) * (η / M))) ^ e)

theorem fiveObservableEstimate_count (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (A : SquareTorusRows L 5 p) :
    ((fiveObservableEstimate X (m := m) O ε η A).run.2.toAdd : ℝ) ≤
      fiveObservableCostBound (Fintype.card (TorusVertex L L)) p m ε η := by
  classical
  let N := Fintype.card (TorusVertex L L)
  let M : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let r := fiveFixedReadoutRadius N p m (ε / M) (η / M)
  let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r 5 p else 0
  have hM : 0 < M := outcomeCap_pos p m
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ (outcomeCap p m : ℝ)
    have hM' : (0 : ℝ) < (outcomeCap p m : ℝ) := hM
    have hNat : 0 < outcomeCap p m := by exact_mod_cast hM'
    exact_mod_cast (Nat.one_le_of_lt hNat)
  have hs (u : ℝ) (hu : u ≤ 1) : u / M ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hu.trans hM1)
  let j : I := default
  have hCount := fiveProjectorEstimate_count X hm (productProjectorVectors j)
    (div_pos hε hM) (hs ε hε1) (div_pos hη hM) (hs η hη1) A
  have hk := fiveProjectorEstimate_exact_cost X (m := m) (productProjectorVectors j) (ε / M) (η / M) A
  rw [hk] at hCount
  change (k : ℝ) ≤ _ at hCount
  have hcard : (Fintype.card I : ℝ) ≤ M := by
    change (Fintype.card (ProductProjectorIndex X p) : ℝ) ≤ (outcomeCap p m : ℝ)
    exact_mod_cast (card_productProjectorIndex_le (X := X) (p := p) (m := m) (NeZero.pos p)
      (by simpa using hm))
  have hXm : (X.card : ℝ) ≤ m := by exact_mod_cast hm
  rw [fiveObservableEstimate_run]
  unfold fiveObservableCostBound
  change (↑(Fintype.card I * (X.card + 3 + k)) : ℝ) ≤ _
  push_cast
  gcongr
  simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using hCount

end PEPSProofs.FrontierFive

import PEPSProofs.GaugeGroupingColumnSeamOperator
import PEPSProofs.GaugeGroupingColumnSweepCoefficients
import PEPSProofs.GaugeGroupingColumnBoundaryClose

/-! The serial rectangular matrix has the same entries as the native column contraction. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Kronecker

namespace PEPSProofs.GaugeGrouping

private def horizontalPairsEquiv (d k n : ℕ) :
    ((Fin n → Fin (k+1) → Fin d) × (Fin n → Fin (k+1) → Fin d)) ≃
      (Fin n × Fin (k+1) → Fin d × Fin d) where
  toFun q e := (q.2 e.1 e.2, q.1 e.1 e.2)
  invFun H := (fun j y ↦ (H (j,y)).2, fun j y ↦ (H (j,y)).1)
  left_inv _ := rfl
  right_inv H := funext fun f ↦ by rcases f with ⟨j,y⟩; rfl

/-- The matrix of one whole column, including the seam operation just to its west. -/
def gaugeColumnStep {p d k n : ℕ}
    (A : Fin (n+1) → Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (KH : Fin n × Fin (k+1) → Matrix (Fin d) (Fin d) ℂ)
    (KV : Fin (n+1) × Fin k → Matrix (Fin d) (Fin d) ℂ)
    (x : Fin (n+1)) :
    Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ :=
  gaugeColumnAfterSeam (gaugeColumnMatrix (A x) (fun j ↦ KV (x,j)))
    (Fin.cases (fun _ ↦ 1) (fun j y ↦ KH (j,y)) x)

private theorem gaugeColumnStep_zero {p d k n : ℕ}
    (A : Fin (n+1) → Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (KH : Fin n × Fin (k+1) → Matrix (Fin d) (Fin d) ℂ)
    (KV : Fin (n+1) × Fin k → Matrix (Fin d) (Fin d) ℂ) :
    gaugeColumnStep A KH KV 0 = gaugeColumnMatrix (A 0) (fun j ↦ KV (0,j)) := by
  unfold gaugeColumnStep gaugeColumnAfterSeam
  rw [Fin.cases_zero, gaugeSeamOperator_identity, Matrix.one_kronecker_one, Matrix.mul_one]

/-- An arbitrary record on a horizontal interface enters the contraction exactly once,
before the column at its head. -/
theorem gaugeColumnNetwork_eq_columnSweep {p d k n : ℕ}
    (A : Fin (n+1) → Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (KH : Fin n × Fin (k+1) → Matrix (Fin d) (Fin d) ℂ)
    (KV : Fin (n+1) × Fin k → Matrix (Fin d) (Fin d) ℂ)
    (θ : RectangleBoundaryLeg (k+1) (n+1) → Fin d)
    (σ : Fin (n+1) → Fin (k+1) → Fin p) :
    gaugeColumnNetwork A KH KV θ σ =
      gaugeColumnSweep (n+1) (gaugeColumnStep A KH KV)
        ((fun y ↦ θ (.inl (true,y))),σ)
        ((fun y ↦ θ (.inl (false,y))), (fun x ↦ (θ (.inr (false,x)), θ (.inr (true,x))))) := by
  classical
  symm
  rw [gaugeColumnSweep_succ_apply]
  unfold gaugeColumnNetwork
  rw [← (horizontalPairsEquiv d k n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  let east := fun y : Fin (k+1) ↦ θ (.inl (true,y))
  let west := fun y : Fin (k+1) ↦ θ (.inl (false,y))
  let a := fun x : Fin (n+1) ↦ (θ (.inr (false,x)),θ (.inr (true,x)))
  let T (x : Fin (n+1)) := gaugeColumnMatrix (A x) (fun j ↦ KV (x,j))
  let e (x : Fin (n+1)) : Fin (k+1) → Fin d := Fin.lastCases east tail x
  have hsingle : (∏ x : Fin (n+1), gaugeColumnStep A KH KV x (e x,σ x)
      (Fin.cases west tail x,a x)) =
      (T 0 (e 0,σ 0) (west,a 0)) *
      ∑ head : Fin n → Fin (k+1) → Fin d,
        ∏ j : Fin n, (∏ y : Fin (k+1), KH (j,y) (head j y) (tail j y)) *
          T j.succ (e j.succ,σ j.succ) (head j,a j.succ) := by
    rw [Fin.prod_univ_succ, gaugeColumnStep_zero, Fin.cases_zero]
    have hs (j : Fin n) :
        gaugeColumnStep A KH KV j.succ (e j.succ,σ j.succ) (Fin.cases west tail j.succ,a j.succ) =
        ∑ head : Fin (k+1) → Fin d, (∏ y, KH (j,y) (head y) (tail j y)) *
          T j.succ (e j.succ,σ j.succ) (head,a j.succ) := by
      unfold gaugeColumnStep
      simp only [Fin.cases_succ]
      exact gaugeColumnAfterSeam_apply _ _ _ _ _ _
    simp_rw [hs]
    rw [Fintype.prod_sum]
  change (∏ x, gaugeColumnStep A KH KV x (e x,σ x) (Fin.cases west tail x,a x)) = _
  rw [hsingle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun head _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have heast (x : Fin (n+1)) :
      (fun y ↦ Fin.lastCases (east y) (fun j ↦ tail j y) x) = e x := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) x <;> funext y <;> simp [e]
  have hwest (x : Fin (n+1)) :
      (fun y ↦ Fin.cases (west y) (fun j ↦ head j y) x) = Fin.cases west head x := by
    refine Fin.cases ?_ (fun j ↦ ?_) x <;> funext y <;> simp
  change T 0 (e 0,σ 0) (west,a 0) * ((∏ j, ∏ y, KH (j,y) (head j y) (tail j y)) *
      ∏ j : Fin n, T j.succ (e j.succ,σ j.succ) (head j,a j.succ)) =
    (∏ f, KH f (head f.1 f.2) (tail f.1 f.2)) *
      ∏ x : Fin (n+1), T x ((fun y ↦ Fin.lastCases (east y) (fun j ↦ tail j y) x),σ x)
        ((fun y ↦ Fin.cases (west y) (fun j ↦ head j y) x),a x)
  simp_rw [heast, hwest]
  rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.cases_zero]
  simp only [Fin.cases_succ]
  ring


/-- The sweep input consists of the west labels, all top and bottom labels,
and the east labels used in the final Bell contraction. -/
def gaugeSweepBoundaryEquiv (d k n : ℕ) :
    (((Fin (k+1) → Fin d) × (Fin (n+1) → Fin d × Fin d)) × (Fin (k+1) → Fin d)) ≃
      (RectangleBoundaryLeg (k+1) (n+1) → Fin d) where
  toFun
    | ((west,vertical),east), .inl (false,y) => west y
    | ((west,vertical),east), .inl (true,y) => east y
    | ((west,vertical),east), .inr (false,x) => (vertical x).1
    | ((west,vertical),east), .inr (true,x) => (vertical x).2
  invFun θ := ((fun y ↦ θ (.inl (false,y)), fun x ↦ (θ (.inr (false,x)), θ (.inr (true,x)))),
    fun y ↦ θ (.inl (true,y)))
  left_inv q := by
    rcases q with ⟨⟨west,vertical⟩,east⟩
    rfl
  right_inv θ := by
    funext e
    rcases e with ⟨side,j⟩ | ⟨side,j⟩ <;> cases side <;> rfl

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Reindexing the exact whole native physical matrix gives the serial column operator
after its one final east-boundary contraction. -/
theorem regionalPhysicalMatrix_eq_columnSweep {p d a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ) :
    let R : Finset (TorusVertex L L) := torusContiguousRectangle a b (n+1) (k+1)
    let F := rectangleWireGridSiteEquiv hx hy
    let I := rectangleInternalBondEquiv hx hy hn hk
    let B := nativeRectangleBoundaryLegEquiv a b (k+1) (n+1) (by omega) (by omega) hx hy hn hk
    let Eout := (F.symm.arrowCongr (Equiv.refl (Fin p))).trans (Equiv.curry _ _ _)
    let Ein := (B.symm.arrowCongr (Equiv.refl (Fin d))).trans (gaugeSweepBoundaryEquiv d k n).symm
    Matrix.reindex Eout Ein (regionalPhysicalMatrix R K A) =
      columnBoundaryClose (gaugeColumnSweep (n+1) (gaugeColumnStep
        (fun x y q s ↦ A (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s)
        (fun e ↦ K (I (.inl e)).val) (fun e ↦ K (I (.inr e)).val))) := by
  intro R F I B Eout Ein
  ext σ ⟨⟨west,vertical⟩,east⟩
  let θ := gaugeSweepBoundaryEquiv d k n ((west,vertical),east)
  have hθ : (Ein.symm ((west,vertical),east)) ∘ B = θ := by
    funext j
    change θ (B.symm (B j)) = θ j
    rw [B.symm_apply_apply]
  have hσ (x : Fin (n+1)) (y : Fin (k+1)) : Eout.symm σ (F (x,y)) = σ x y := by
    change σ (F.symm (F (x,y))).1 (F.symm (F (x,y))).2 = σ x y
    rw [F.symm_apply_apply]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change graphOpenInsertedRegion R (fun e ↦ K e.val) A
      (Ein.symm ((west,vertical),east)) (Eout.symm σ) = _
  rw [graphOpenInsertedRegion_eq_gaugeColumnNetwork hx hy hn hk, hθ]
  change gaugeColumnNetwork
    (fun x y q s ↦ A (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s)
    (fun e ↦ K (I (.inl e)).val) (fun e ↦ K (I (.inr e)).val) θ
    (fun x y ↦ Eout.symm σ (F (x,y))) = _
  have hp : (fun x y ↦ Eout.symm σ (F (x,y))) = σ := funext fun x ↦ funext (hσ x)
  rw [hp, gaugeColumnNetwork_eq_columnSweep]
  rfl

end PEPSProofs.GaugeGrouping

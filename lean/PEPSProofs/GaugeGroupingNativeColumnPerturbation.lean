import PEPSProofs.GaugeGroupingNativeColumnSweep
import PEPSProofs.GaugeGroupingColumnSweepNorm
import PEPSProofs.GaugeGroupingColumnOperator
import QICLean.Analysis.TraceNormNet

/-! Uniform operator-norm perturbation of an actual open rectangle. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

/-- A common constant for a bounded-height column and its sitewise perturbation. -/
def gaugeColumnPerturbationConstant (p d k : ℕ) : ℝ :=
  max 1
    ((Fintype.card ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p)) : ℝ) *
      Fintype.card ((Fin (k+1) → Fin d) × Fin d × Fin d) *
      (Fintype.card (Fin k → Fin d × Fin d) * Fintype.card (Fin k ⊕ Fin (k+1)) *
        2 ^ Fintype.card (Fin k ⊕ Fin (k+1))))

private theorem gaugeColumnMatrix_zero {p d k : ℕ} (K : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    gaugeColumnMatrix (p := p) (fun _ _ _ ↦ 0) K = 0 := by
  ext o i
  simp [gaugeColumnMatrix]

theorem gaugeColumnMatrix_perturbation_constant {p d k : ℕ}
    (A B : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ) (K : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hA : ∀ y q s, ‖A y q s‖ ≤ 1) (hK : ∀ j x y, ‖K j x y‖ ≤ 1)
    (hAB : ∀ y q s, ‖B y q s - A y q s‖ ≤ u) :
    ‖gaugeColumnMatrix B K - gaugeColumnMatrix A K‖ ≤ gaugeColumnPerturbationConstant p d k * u :=
  (gaugeColumnMatrix_perturbation A B K u hu hu₁ hA hK hAB).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)

theorem gaugeColumnMatrix_norm_le_constant {p d k : ℕ}
    (A : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ) (K : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ y q s, ‖A y q s‖ ≤ 1) (hK : ∀ j x y, ‖K j x y‖ ≤ 1) :
    ‖gaugeColumnMatrix A K‖ ≤ gaugeColumnPerturbationConstant p d k := by
  have h := gaugeColumnMatrix_perturbation_constant A (fun _ _ _ ↦ 0) K 1 zero_le_one le_rfl hA hK
    (fun y q s ↦ by simpa only [zero_sub, norm_neg] using hA y q s)
  simpa only [gaugeColumnMatrix_zero, zero_sub, norm_neg, mul_one] using h

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Each normalized insertion has norm at most one, so the same bound holds for the
coherent and recorded contractions. Only the specified exceptional columns carry a
constant multiplicative penalty. -/
theorem regionalPhysicalMatrix_columnPerturbation {p d a b k n : ℕ} [NeZero d]
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (A B : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, ‖K e‖ ≤ 1) (special : Fin (n+1) → Bool) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    let R : Finset (TorusVertex L L) := torusContiguousRectangle a b (n+1) (k+1)
    let F := rectangleWireGridSiteEquiv hx hy
    let I := rectangleInternalBondEquiv hx hy hn hk
    (∀ v ∈ R, ∀ q s, ‖A v q s‖ ≤ 1) →
    (∀ v ∈ R, ∀ q s, ‖B v q s - A v q s‖ ≤ u) →
    (∀ x, special x = false →
      ‖gaugeColumnMatrix (fun y q s ↦ A (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s)
        (fun j ↦ K (I (.inr (x,j))).val)‖ ≤ 1) →
    let C := gaugeColumnPerturbationConstant p d k
    ‖regionalPhysicalMatrix R K B - regionalPhysicalMatrix R K A‖ ≤
      Real.sqrt (Fintype.card (Fin (k+1) → Fin d)) *
        ((n+1 : ℕ)*(C*u)*(2*C)^(∑ j, if special j then 1 else 0 : ℕ)*(1+C*u)^(n+1)) := by
  classical
  intro R F I hA hAB hnormal C
  let VA (x : Fin (n+1)) (y : Fin (k+1)) (q : Fin 4 → Fin d) (s : Fin p) :=
    A (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s
  let VB (x : Fin (n+1)) (y : Fin (k+1)) (q : Fin 4 → Fin d) (s : Fin p) :=
    B (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s
  let KH (e : Fin n × Fin (k+1)) := K (I (.inl e)).val
  let KV (e : Fin (n+1) × Fin k) := K (I (.inr e)).val
  let A' := gaugeColumnStep VA KH KV
  let B' := gaugeColumnStep VB KH KV
  have hKV (x : Fin (n+1)) (j : Fin k) (i t : Fin d) : ‖KV (x,j) i t‖ ≤ 1 :=
    (Matrix.norm_apply_le_l2_opNorm _ _ _).trans (hK _)
  have hKH (x : Fin (n+1)) (j : Fin (k+1)) :
      ‖(Fin.cases (motive := fun _ ↦ Fin (k+1) → Matrix (Fin d) (Fin d) ℂ)
        (fun _ ↦ 1) (fun i y ↦ KH (i,y)) x) j‖ ≤ 1 := by
    refine Fin.cases ?_ (fun i ↦ ?_) x
    · simp
    · exact hK _
  have hA' (x : Fin (n+1)) : ‖A' x‖ ≤ if special x then C else 1 := by
    unfold A' gaugeColumnStep
    refine (norm_gaugeColumnAfterSeam_le _ _ (hKH x)).trans ?_
    cases hs : special x
    · simp only [Bool.false_eq_true, ite_false]
      exact hnormal x hs
    · rw [ite_eq_left rfl]
      exact gaugeColumnMatrix_norm_le_constant _ _ (fun y _ _ ↦ hA _ (F (x,y)).property _ _) (hKV x)
  have hAB' (x : Fin (n+1)) : ‖B' x - A' x‖ ≤ C*u := by
    unfold B' A' gaugeColumnStep
    rw [← gaugeColumnAfterSeam_sub]
    exact (norm_gaugeColumnAfterSeam_le _ _ (hKH x)).trans
      (gaugeColumnMatrix_perturbation_constant _ _ _ u hu hu₁
        (fun y _ _ ↦ hA _ (F (x,y)).property _ _) (hKV x)
        (fun y _ _ ↦ hAB _ (F (x,y)).property _ _))
  have hC : 1 ≤ C := le_max_left _ _
  have hs := (gaugeColumnSweep_perturbation C u hC hu (n+1) A' B' special hA' hAB').2
  have hclose := (norm_columnBoundaryClose_le
    (gaugeColumnSweep (n+1) B' - gaugeColumnSweep (n+1) A')).trans
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  rw [columnBoundaryClose_sub] at hclose
  let D := nativeRectangleBoundaryLegEquiv a b (k+1) (n+1) (by omega) (by omega) hx hy hn hk
  let Eout := (F.symm.arrowCongr (Equiv.refl (Fin p))).trans (Equiv.curry _ _ _)
  let Ein := (D.symm.arrowCongr (Equiv.refl (Fin d))).trans (gaugeSweepBoundaryEquiv d k n).symm
  have hAA : Matrix.reindex Eout Ein (regionalPhysicalMatrix R K A) =
      columnBoundaryClose (gaugeColumnSweep (n+1) A') := regionalPhysicalMatrix_eq_columnSweep hx hy hn hk A K
  have hBB : Matrix.reindex Eout Ein (regionalPhysicalMatrix R K B) =
      columnBoundaryClose (gaugeColumnSweep (n+1) B') := regionalPhysicalMatrix_eq_columnSweep hx hy hn hk B K
  have hback : Matrix.reindex Eout.symm Ein.symm
      (columnBoundaryClose (gaugeColumnSweep (n+1) B') -
        columnBoundaryClose (gaugeColumnSweep (n+1) A')) =
      regionalPhysicalMatrix R K B - regionalPhysicalMatrix R K A := by
    rw [← hAA, ← hBB]
    ext o i
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [← hback]
  exact (Matrix.l2_opNorm_reindex_le _ _ _).trans hclose

end PEPSProofs.GaugeGrouping

import PEPSProofs.BornSparseHistoryArithmetic
import PEPSProofs.CircuitActivity
import PEPSProofs.CircuitCertificate
import PEPSProofs.CircuitTransport

/-! Circuits for the actual candidate weights of the sparse sampler in
`ext:thm:sampler`. No cancellation or positivity assumptions are needed
to certify the program, even on inputs with vanishing partial contractions. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open ReadoutBorn
open TorusArithmetic (torusActivityCount realProduct run_realProduct)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

theorem sparseDefect (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (v : TorusVertex L L) (s : Fin p) (i : SiteIndex (torusGraph L L) D v) :
    Cost rows 0 (fun A ↦ bornDefectRows A H y v s i) := by
  by_cases hv : v ∈ H
  · simp only [bornDefectRows, dite_eq_left hv]
    exact input _ _ _
  · simp only [bornDefectRows, dite_eq_right hv]
    exact input _ _ _

variable [Fact (2 < L)]

/-- Restrict the circuit to the same guard torus as the contraction program. -/
theorem sparseBall (hD : D ≠ 0) (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (v : TorusVertex L L) (r : ℕ) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall v r) :
    RealCost rows (bornSparseBallCount L D p r)
      (fun A : SquareTorusRows L D p ↦ partialContraction (bornDefectRows A H y) U) := by
  unfold bornSparseBallCount
  by_cases hL : 2 * r + 3 ≤ L
  · rw [min_eq_right hL]
    let _ : NeZero (2 * r + 3) := ⟨by omega⟩
    let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
    let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
    let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
    let iso := guardedTorusSupportIso hL v target U hU
    rw [funext fun A ↦ partialContraction_transportRows iso (bornDefectRows A H y) hD]
    exact activity (fun A ↦ iso.transportRows (bornDefectRows A H y))
      (transport iso (fun A ↦ bornDefectRows A H y) (sparseDefect H y)) _
  · rw [min_eq_left (Nat.le_of_not_ge hL)]
    exact activity (fun A ↦ bornDefectRows A H y) (sparseDefect H y) U

private theorem sparseRatio (hD : D ≠ 0) (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (v : TorusVertex L L) (r : ℕ) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall v r) :
    let W := fun A : SquareTorusRows L D p ↦ bornSharpBallRatioArithmetic A H y v r U hU
    let k := bornSparseBallRatioCount L D p r
    (∀ A, (W A).run.2.toAdd = k) ∧ RealCost rows k (fun A ↦ (W A).run.1) := by
  simp only [run_bornSharpBallRatioArithmetic _ hD, bornSparseBallRatioCount, two_mul]
  refine ⟨fun _ ↦ rfl, ?_⟩
  exact real_div (sparseBall hD H y v r (insert v U)
    (Finset.insert_subset (by simp [torusPrefixBall]) hU)) (sparseBall hD H y v r U hU)

/-- For a measured site the program contracts the singleton directly.
For an ordinary site it divides on the actual truncated mask. -/
private theorem sparseSite (hD : D ≠ 0) (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (i : Fin (L * L)) (r : ℕ) :
    let W := fun A : SquareTorusRows L D p ↦ bornSharpOrderedSiteArithmetic A H y i r
    let k := bornSharpOrderedSiteCount H i D p r
    (∀ A, (W A).run.2.toAdd = k) ∧ RealCost rows k (fun A ↦ (W A).run.1) := by
  let v := (rowMajorIndex L).symm i
  by_cases hv : (rowMajorIndex L).symm i ∈ H
  · have hL : 3 ≤ L := Fact.out (p := 2 < L)
    have h := sparseBall hD H y v 0 {v} (Finset.singleton_subset_iff.mpr (by simp [torusPrefixBall]))
    simp only [bornSparseBallCount, Nat.mul_zero, Nat.zero_add, min_eq_right hL] at h
    simp only [bornSharpOrderedSiteArithmetic, bornSharpOrderedSiteCount, hv, ite_true,
      bornIsolatedInsertionArithmetic, run_bornSparseBallArithmetic _ hD,
      bornSparseBallCount, Nat.mul_zero, Nat.zero_add, min_eq_right hL]
    exact ⟨fun _ ↦ rfl, h⟩
  · simp only [bornSharpOrderedSiteArithmetic, bornSharpOrderedSiteCount, hv, ite_false,
      bornSharpSparseTruncatedInsertionArithmetic]
    exact sparseRatio hD H y v (r + 1) _ _

private theorem runSparseVector {n : ℕ} (f : Fin n → Arithmetic ℝ) :
    (Vector.ofFnM f).run = (Vector.ofFn fun i ↦ (f i).run.1,
      Multiplicative.ofAdd (∑ i, (f i).run.2.toAdd)) := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]; rfl
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    simp only [run_bind, ih, run_pure]
    rw [Vector.ofFn_succ, Fin.sum_univ_castSucc]
    congr 1

/-- Multiply values with different individual budgets, paying one gate
per entry as in `realProduct`. -/
private theorem sparseProduct {Ω : Type} {Γ : Set (Wire Ω)} {n : ℕ}
    (f : Fin n → Ω → ℝ) (k : Fin n → ℕ) (h : ∀ i, RealCost Γ (k i) (f i)) :
    RealCost Γ ((∑ i, k i) + n) (fun x ↦ ∏ i, f i x) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact Builds.const _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.prod_univ_castSucc]
    have hpre := ih (fun i ↦ f i.castSucc) (fun i ↦ k i.castSucc) (fun i ↦ h i.castSucc)
    exact (real_mul hpre (h (Fin.last n))).bound (by omega)

/-- The reported counter is independent of both the input tensor and
the candidate labels. It pays for the program's true output on every input. -/
theorem sparseWeight_spec (hD : D ≠ 0) (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ) :
    (∀ A : SquareTorusRows L D p, (bornSharpSparseOrderedArithmetic A H y r).run.2.toAdd =
      bornSharpSparseOrderedCount H D p r) ∧
    RealCost (rows (D := D)) (bornSharpSparseOrderedCount H D p r)
      (fun A ↦ (bornSharpSparseOrderedArithmetic A H y r).run.1) := by
  by_cases hr : L / 2 ≤ r + 1
  · have hFit : L ≤ 2 * (r + 1) + 3 := by omega
    simp only [bornSharpSparseOrderedArithmetic, bornSharpSparseOrderedCount, hr, ite_true,
      fun A ↦ run_bornSharpFullHistoryArithmetic A H y r hr, bornSparseBallCount, min_eq_left hFit]
    exact ⟨fun _ ↦ rfl, activity (fun A ↦ bornDefectRows A H y) (sparseDefect H y) Finset.univ⟩
  · have hc (i : Fin (L * L)) (A : SquareTorusRows L D p) := (sparseSite hD H y i r).1 A
    simp only [bornSharpSparseOrderedArithmetic, bornSharpSparseOrderedCount, hr, ite_false,
      run_bind, runSparseVector, Vector.toList_ofFn, run_realProduct, List.length_ofFn,
      Fin.prod_ofFn, hc]
    exact ⟨fun _ ↦ rfl, sparseProduct (fun i A ↦ (bornSharpOrderedSiteArithmetic A H y i r).run.1)
      (fun i ↦ bornSharpOrderedSiteCount H i D p r) (fun i ↦ (sparseSite hD H y i r).2)⟩

/-- A single straight-line circuit for each fixed candidate history. -/
theorem sparseWeight (hD : D ≠ 0) (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ) :
    RealEval (rows (D := D)) (fun A ↦ bornSharpSparseOrderedArithmetic A H y r) := by
  exact ⟨bornSharpSparseOrderedCount H D p r, sparseWeight_spec hD H y r⟩

end PEPSProofs.Circuit

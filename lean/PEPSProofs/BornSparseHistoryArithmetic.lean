import PEPSProofs.BornSparseBallArithmetic
import PEPSProofs.BornSparseHistoryEstimate

/-! Arithmetic for the measured-first sharp history normalizer estimate. -/

open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open TorusArithmetic (realProduct run_realProduct torusActivityCount torusActivityCount_le)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Evaluate a site ratio by its exact isolated contraction or by the guarded
truncation for the ordinary part of the order. -/
def bornSharpOrderedSiteArithmetic (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (i : Fin (L * L)) (r : ℕ) : Arithmetic ℝ :=
  let v := (rowMajorIndex L).symm i
  if v ∈ H then bornIsolatedInsertionArithmetic (bornDefectRows A H y) v
  else bornSharpSparseTruncatedInsertionArithmetic A H y H (rowMajorPrefix L i) v r

def bornSharpOrderedSiteCount (H : Finset (TorusVertex L L)) (i : Fin (L * L)) (D p r : ℕ) : ℕ :=
  if (rowMajorIndex L).symm i ∈ H then torusActivityCount 3 D p
  else bornSparseBallRatioCount L D p (r + 1)

theorem run_bornSharpOrderedSiteArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (i : Fin (L * L)) (r : ℕ) {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ H, ∀ z ∈ H, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    (hF : ∀ U, partialContraction (bornDefectRows A H y) U ≠ 0) :
    (bornSharpOrderedSiteArithmetic A H y i r).run =
      (bornSharpOrderedLocalRatio A H y i r, Multiplicative.ofAdd (bornSharpOrderedSiteCount H i D p r)) := by
  let v := (rowMajorIndex L).symm i
  by_cases hv : (rowMajorIndex L).symm i ∈ H
  · have hf : v ∉ H ∩ rowMajorPrefix L i := fun h ↦ root_not_mem_rowMajorPrefix L i (Finset.mem_inter.mp h).2
    simpa only [bornSharpOrderedSiteArithmetic, bornSharpOrderedSiteCount, bornSharpOrderedLocalRatio,
      bornSparseOrderedLocalMask, v, hv, ite_true] using
      run_bornSharpIsolatedInsertionArithmetic A hD H H (H ∩ rowMajorPrefix L i) y v
        hv Finset.inter_subset_left hf hσ hsep (hF _)
  · simpa only [bornSharpOrderedSiteArithmetic, bornSharpOrderedSiteCount, bornSharpOrderedLocalRatio,
      bornSparseOrderedLocalMask, localRowMajorPrefix, v, hv, ite_false] using
      run_bornSharpSparseTruncatedInsertionArithmetic A hD H y H (rowMajorPrefix L i) v r hσ hsep (hF _)

private theorem run_vectorOfFnM_varying {α : Type} {n : ℕ} (f : Fin n → Arithmetic α)
    (values : Fin n → α) (cost : Fin n → ℕ)
    (h : ∀ i, (f i).run = (values i, Multiplicative.ofAdd (cost i))) :
    (Vector.ofFnM f).run = (Vector.ofFn values, Multiplicative.ofAdd (∑ i, cost i)) := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]; rfl
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    simp only [run_bind, ih (fun i ↦ f i.castSucc) (fun i ↦ values i.castSucc)
      (fun i ↦ cost i.castSucc) (fun i ↦ h i.castSucc), h, run_pure]
    rw [Vector.ofFn_succ, Fin.sum_univ_castSucc]
    congr 1

/-- Run the actual guarded ratio contractions once and multiply their results. -/
def bornSharpSparseOrderedArithmetic (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (r : ℕ) : Arithmetic ℝ :=
  if L / 2 ≤ r + 1 then bornSharpFullHistoryArithmetic A H y
  else do
    let ratios ← Vector.ofFnM (fun i ↦ bornSharpOrderedSiteArithmetic A H y i r)
    realProduct ratios.toList

def bornSharpSparseOrderedCount (H : Finset (TorusVertex L L)) (D p r : ℕ) : ℕ :=
  if L / 2 ≤ r + 1 then bornSparseBallCount L D p (r + 1)
  else (∑ i : Fin (L * L), bornSharpOrderedSiteCount H i D p r) + L * L

/-- The returned estimate and the number of scalar operations count all
contractions, divisions and the final product of the local ratios. -/
theorem run_bornSharpSparseOrderedArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ) {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ H, ∀ z ∈ H, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    (hF : ∀ U, partialContraction (bornDefectRows A H y) U ≠ 0) :
    (bornSharpSparseOrderedArithmetic A H y r).run =
      (bornSharpSparseOrderedEstimate A H y r, Multiplicative.ofAdd (bornSharpSparseOrderedCount H D p r)) := by
  by_cases hr : L / 2 ≤ r + 1
  · simpa only [bornSharpSparseOrderedArithmetic, bornSharpSparseOrderedEstimate,
      bornSharpSparseOrderedCount, hr, ite_true] using run_bornSharpFullHistoryArithmetic A H y r hr
  · have h := run_vectorOfFnM_varying (fun i ↦ bornSharpOrderedSiteArithmetic A H y i r)
      (fun i ↦ bornSharpOrderedLocalRatio A H y i r) (fun i ↦ bornSharpOrderedSiteCount H i D p r)
      (fun i ↦ run_bornSharpOrderedSiteArithmetic A hD H y i r hσ hsep hF)
    simp only [bornSharpSparseOrderedArithmetic, bornSharpSparseOrderedEstimate,
      bornSharpSparseOrderedCount, hr, ite_false, run_bind, h, Vector.toList_ofFn,
      run_realProduct, List.length_ofFn, Fin.prod_ofFn]
    rfl

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- One fixed-history estimate has the claimed linear number of ball
contractions, each exponential only in the truncation radius. -/
theorem bornSharpSparseOrderedCount_le (H : Finset (TorusVertex L L)) (hD : 2 ≤ D) (r : ℕ) :
    bornSharpSparseOrderedCount H D p r ≤ L * L * ((6 * p + 22) * D ^ (16 * r + 48)) := by
  let K := D ^ (16 * r + 48)
  have hL : 0 < L := NeZero.pos L
  have hN : 1 ≤ L * L := Nat.mul_pos hL hL
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hRatio : bornSparseBallRatioCount L D p (r + 1) ≤ (6 * p + 21) * K := by
    have h := bornSparseBallRatioCount_le (p := p) hL hD (r + 1)
    exact h
  have hMeasured : torusActivityCount 3 D p ≤ (6 * p + 21) * K := by
    refine (torusActivityCount_le (L := 3) (by decide) hD).trans ?_
    refine Nat.mul_le_mul (by omega) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  unfold bornSharpSparseOrderedCount
  split
  · calc
      bornSparseBallCount L D p (r + 1) ≤ bornSparseBallRatioCount L D p (r + 1) := by
        simp only [bornSparseBallRatioCount]
        omega
      _ ≤ (6 * p + 21) * K := hRatio
      _ ≤ L * L * ((6 * p + 22) * K) := by
        calc
          _ ≤ 1 * ((6 * p + 22) * K) := by
            rw [one_mul]
            exact Nat.mul_le_mul_right K (by omega)
          _ ≤ _ := Nat.mul_le_mul_right _ hN
  · have hsum : (∑ i : Fin (L * L), bornSharpOrderedSiteCount H i D p r) ≤ L * L * ((6 * p + 21) * K) := by
      calc
        _ ≤ ∑ _i : Fin (L * L), (6 * p + 21) * K := by
          apply Finset.sum_le_sum
          intro i _
          unfold bornSharpOrderedSiteCount
          split
          · exact hMeasured
          · exact hRatio
        _ = _ := by simp
    change _ ≤ L * L * ((6 * p + 22) * K)
    calc
      _ ≤ L * L * ((6 * p + 21) * K) + L * L := Nat.add_le_add_right hsum _
      _ ≤ L * L * ((6 * p + 21) * K) + L * L * K :=
        Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (L * L) hK) _
      _ = _ := by ring

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Computing any fixed number of history normalizers takes polynomially
many operations when the prefix radius is chosen logarithmically. -/
theorem bornSharpSparseOrderedCount_polynomial (H : Finset (TorusVertex L L)) (hD : 2 ≤ D)
    {N : ℕ} (hN : 0 < N) (requests : ℕ) {K β ε η : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let r := prefixRadius N K β ε η
    let a := 32 * Real.log D / β
    ((requests * bornSharpSparseOrderedCount H D p r : ℕ) : ℝ) ≤
      ((6 * p + 22) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ a) *
        ((requests * (L * L) : ℕ) : ℝ) * ((N : ℝ) / (ε * η)) ^ a := by
  intro r a
  have hcount : ((bornSharpSparseOrderedCount H D p r : ℕ) : ℝ) ≤
      (L : ℝ) * L * ((6 * p + 22) * (D : ℝ) ^ (16 * r + 48)) := by
    exact_mod_cast bornSharpSparseOrderedCount_le (p := p) H hD r
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hpow : (D : ℝ) ^ (16 * r + 48) ≤ ((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ a) *
      ((N : ℝ) / (ε * η)) ^ a := by
    have h := prefix_radius_power_le hN hK hβ hε hε₁ hη hη₁ hd 16 48
    norm_num [r, a] at h ⊢
    exact h
  calc
    _ ≤ (requests : ℝ) * ((L : ℝ) * L * ((6 * p + 22) * (D : ℝ) ^ (16 * r + 48))) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ (requests : ℝ) * ((L : ℝ) * L * ((6 * p + 22) * (((D : ℝ) ^ (64 : ℕ) *
        prefixRadiusFactor K β ^ a) * ((N : ℝ) / (ε * η)) ^ a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
        (by positivity)) (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

private def realHistoryWeightSum : List ℝ → Arithmetic ℝ
  | [] => pure 0
  | x :: xs => do
    let y ← realHistoryWeightSum xs
    WriterT.mk (x + y, Multiplicative.ofAdd 1)

private theorem run_realHistoryWeightSum (xs : List ℝ) :
    (realHistoryWeightSum xs).run = (xs.sum, Multiplicative.ofAdd xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [realHistoryWeightSum, run_bind, ih, WriterT.run_mk, List.sum_cons, List.length_cons]
    rfl

/-- Count the common sum and divisions after computing each proposed
outcome weight once. -/
def countedNormalizedWeights {m : ℕ} (w : Fin m → Arithmetic ℝ) : Arithmetic (Vector ℝ m) := do
  let weights ← Vector.ofFnM w
  let total ← realHistoryWeightSum weights.toList
  Vector.ofFnM (fun a : Fin m ↦ WriterT.mk (weights[a.val] / total, Multiplicative.ofAdd 1))

theorem run_countedNormalizedWeights {m : ℕ} (w : Fin m → Arithmetic ℝ)
    (Z : Fin m → ℝ) (c : ℕ) (h : ∀ a, (w a).run = (Z a, Multiplicative.ofAdd c)) :
    (countedNormalizedWeights w).run =
      (Vector.ofFn (fun a ↦ Z a / ∑ b, Z b), Multiplicative.ofAdd (m * (c + 2))) := by
  have hWeights := TNLean.MPS.AreaLaw.RationalContractionCost.run_vectorOfFnM w Z h
  have hQuot :
      (Vector.ofFnM (m := Arithmetic) (fun a : Fin m ↦
        WriterT.mk ((Vector.ofFn Z)[a.val] / ∑ b, Z b, Multiplicative.ofAdd 1))).run =
        (Vector.ofFn (fun a ↦ Z a / ∑ b, Z b), Multiplicative.ofAdd (m * 1)) := by
    apply TNLean.MPS.AreaLaw.RationalContractionCost.run_vectorOfFnM
    intro a
    simp only [WriterT.run_mk, Vector.getElem_ofFn]
  simp only [countedNormalizedWeights, run_bind, hWeights, Vector.toList_ofFn,
    run_realHistoryWeightSum, List.length_ofFn, Fin.sum_ofFn, hQuot]
  congr 1
  change m * c + (m + m * 1) = m * (c + 2)
  ring

/-- Compute and normalize all sharp-history candidate weights. -/
def bornSharpConditionalArithmetic (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (labels : Fin p → H → Fin p) (r : ℕ) : Arithmetic (Vector ℝ p) :=
  countedNormalizedWeights (fun a ↦ bornSharpSparseOrderedArithmetic A H (labels a) r)

/-- One conditional update costs the sharp-history normalizer estimates,
one addition per outcome, and one division per outcome. -/
theorem run_bornSharpConditionalArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (labels : Fin p → H → Fin p) (r : ℕ) {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ H, ∀ z ∈ H, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    (hF : ∀ a U, partialContraction (bornDefectRows A H (labels a)) U ≠ 0) :
    let Z (a : Fin p) := bornSharpSparseOrderedEstimate A H (labels a) r
    (bornSharpConditionalArithmetic A H labels r).run =
      (Vector.ofFn (fun a ↦ Z a / ∑ b, Z b),
        Multiplicative.ofAdd (p * (bornSharpSparseOrderedCount H D p r + 2))) := by
  intro Z
  exact run_countedNormalizedWeights _ Z _ (fun a ↦
    run_bornSharpSparseOrderedArithmetic A hD H (labels a) r hσ hsep (hF a))

end PEPSProofs.ReadoutBorn

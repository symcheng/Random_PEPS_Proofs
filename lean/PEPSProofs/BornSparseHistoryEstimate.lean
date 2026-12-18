import PEPSProofs.BornTiltSymmetry
import PEPSProofs.TorusPrefixEstimator
import TNLean.PEPS.TorusRectangleConnectivity

/-! The counted normalizer for a sharp measurement history. The measured
sites have their own prefix, and every ordinary site retains the whole
history before adding its row-major ordinary prefix. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn


variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The measured prefix precedes the ordinary prefix. -/
def bornSparseOrderedMask (H : Finset (TorusVertex L L)) (i : Fin (L * L)) :
    Finset (TorusVertex L L) :=
  if (rowMajorIndex L).symm i ∈ H then H ∩ rowMajorPrefix L i
  else H ∪ rowMajorPrefix L i

/-- Only the ordinary predecessors are truncated. -/
def bornSparseOrderedLocalMask (H : Finset (TorusVertex L L)) (i : Fin (L * L)) (r : ℕ) :
    Finset (TorusVertex L L) :=
  if (rowMajorIndex L).symm i ∈ H then H ∩ rowMajorPrefix L i
  else H ∪ localRowMajorPrefix i r

/-- The exact ratio in the order that inserts measured sites first. -/
def bornSharpOrderedRatio (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (i : Fin (L * L)) : ℝ :=
  torusReadout (bornDefectRows A H y) ((rowMajorIndex L).symm i) (bornSparseOrderedMask H i)

/-- The local ratio used to estimate the history normalizer. -/
def bornSharpOrderedLocalRatio (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (i : Fin (L * L)) (r : ℕ) : ℝ :=
  torusReadout (bornDefectRows A H y) ((rowMajorIndex L).symm i) (bornSparseOrderedLocalMask H i r)

private theorem prod_range_ratios (F : ℕ → ℝ) (N : ℕ) (hF : ∀ i, F i ≠ 0) :
    (∏ i ∈ Finset.range N, F (i + 1) / F i) = F N / F 0 := by
  have hstep (i : ℕ) : (F (i + 1) / F 0) / (F i / F 0) = F (i + 1) / F i := by
    field_simp [hF]
  simpa only [hstep, one_mul] using
    cavity_telescoping (fun i ↦ F i / F 0) 1 N (div_self (hF 0))
      (fun i _ ↦ div_ne_zero (hF i) (hF 0))

omit [Fact (2 < L)] in
/-- Both disjoint parts of the insertion order telescope. The measured
product ends at `H` and the ordinary product begins there. -/
theorem bornSharpOrderedRatio_prod (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (hF : ∀ U, partialContraction (bornDefectRows A H y) U ≠ 0) :
    (∏ i : Fin (L * L), bornSharpOrderedRatio A H y i) =
      partialContraction (bornDefectRows A H y) Finset.univ := by
  let F := partialContraction (bornDefectRows A H y)
  let P (n : ℕ) := F (H ∩ rowMajorPrefix L n)
  let Q (n : ℕ) := F (H ∪ rowMajorPrefix L n)
  have hratio (i : Fin (L * L)) : bornSharpOrderedRatio A H y i =
      P (i.val + 1) / P i * (Q (i.val + 1) / Q i) := by
    let v := (rowMajorIndex L).symm i
    let U := rowMajorPrefix L i
    change F (insert v (if v ∈ H then H ∩ U else H ∪ U)) /
      F (if v ∈ H then H ∩ U else H ∪ U) = _
    dsimp only [P, Q]
    rw [rowMajorPrefix_succ]
    change _ = F (H ∩ insert v U) / F (H ∩ U) * (F (H ∪ insert v U) / F (H ∪ U))
    by_cases hv : v ∈ H
    · have hp : H ∩ insert v U = insert v (H ∩ U) := by
        ext x
        by_cases hx : x = v <;> simp [hx, hv]
      have hq : H ∪ insert v U = H ∪ U := by
        ext x
        by_cases hx : x = v <;> simp [hx, hv]
      rw [ite_eq_left hv, hp, hq, div_self (hF _), mul_one]
    · have hp : H ∩ insert v U = H ∩ U := by
        ext x
        by_cases hx : x = v <;> simp [hx, hv]
      have hq : H ∪ insert v U = insert v (H ∪ U) := by
        ext x
        by_cases hx : x = v <;> simp [hx, hv]
      rw [ite_eq_right hv, hp, hq, div_self (hF _), one_mul]
  simp_rw [hratio]
  rw [Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun i ↦ P (i + 1) / P i),
    Fin.prod_univ_eq_prod_range (fun i ↦ Q (i + 1) / Q i),
    prod_range_ratios P _ (fun _ ↦ hF _), prod_range_ratios Q _ (fun _ ↦ hF _)]
  have hUniv : H ∪ Finset.univ = Finset.univ := by ext x; simp
  simp only [P, Q, rowMajorPrefix_zero, rowMajorPrefix_full, Finset.inter_empty,
    Finset.inter_univ, Finset.union_empty, hUniv, show F ∅ = 1 from
      partialContraction_empty _ hD, div_one, ← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (hF H)

/-- The sharp-history normalizer estimate uses a full sweep at the half-side
cutoff and the product of the measured-first local ratios otherwise. -/
def bornSharpSparseOrderedEstimate (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (r : ℕ) : ℝ :=
  if L / 2 ≤ r + 1 then partialContraction (bornDefectRows A H y) Finset.univ
  else ∏ i : Fin (L * L), bornSharpOrderedLocalRatio A H y i r

omit [Fact (2 < L)] in
/-- An arbitrary fixed history and its truncated ratios give a measurable
normalizer estimate on the original Gaussian probability space. -/
theorem measurable_gaussianGraph_bornSharpSparseOrderedEstimate
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ) :
    Measurable (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
      bornSharpSparseOrderedEstimate (gaussianGraphRows z) H y r) := by
  by_cases h : L / 2 ≤ r + 1
  · simpa only [bornSharpSparseOrderedEstimate, h, ite_true] using
      measurable_gaussianGraph_bornDefectContraction (G := torusGraph L L) (D := D) H Finset.univ y
  · simp only [bornSharpSparseOrderedEstimate, h, ite_false]
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_gaussianGraph_bornDefectContraction H _ y).div
      (measurable_gaussianGraph_bornDefectContraction H _ y)

omit [Fact (2 < L)] in
/-- Positivity of the actual contractions gives positivity of the computed
normalizer, including the branch that contracts the full torus. -/
theorem bornSharpSparseOrderedEstimate_pos (A : SquareTorusRows L D p)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ)
    (hF : ∀ U, 0 < partialContraction (bornDefectRows A H y) U) :
    0 < bornSharpSparseOrderedEstimate A H y r := by
  unfold bornSharpSparseOrderedEstimate
  split
  · exact hF _
  · exact Finset.prod_pos (fun _ _ ↦ div_pos (hF _) (hF _))

omit [Fact (2 < L)] in
/-- The log error of each normalizer is a sum of local log-ratio errors.
Measured sites contribute zero because both masks agree there. -/
theorem bornSharpSparseOrderedEstimate_log_abs_le (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ)
    (hF : ∀ U, 0 < partialContraction (bornDefectRows A H y) U) :
    |Real.log (bornSharpSparseOrderedEstimate A H y r) -
      Real.log (partialContraction (bornDefectRows A H y) Finset.univ)| ≤
      ∑ i : Fin (L * L), if (rowMajorIndex L).symm i ∈ H then 0 else
        |Real.log (bornSharpOrderedLocalRatio A H y i r) - Real.log (bornSharpOrderedRatio A H y i)| := by
  by_cases hr : L / 2 ≤ r + 1
  · simp only [bornSharpSparseOrderedEstimate, hr, ite_true, sub_self, abs_zero]
    exact Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  · simp only [bornSharpSparseOrderedEstimate, hr, ite_false]
    rw [← bornSharpOrderedRatio_prod A hD H y (fun U ↦ (hF U).ne'),
      Real.log_prod (f := fun i : Fin (L * L) ↦ bornSharpOrderedLocalRatio A H y i r)
        (fun _ _ ↦ (div_pos (hF _) (hF _)).ne'),
      Real.log_prod (f := fun i : Fin (L * L) ↦ bornSharpOrderedRatio A H y i)
        (fun _ _ ↦ (div_pos (hF _) (hF _)).ne'), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hv : (rowMajorIndex L).symm i ∈ H <;>
      simp [bornSharpOrderedLocalRatio, bornSharpOrderedRatio,
        bornSparseOrderedMask, bornSparseOrderedLocalMask, hv]

/-- Ordinary predecessors omitted by the truncated insertion ratio. -/
def bornSparseOmittedSites (H : Finset (TorusVertex L L)) (i : Fin (L * L)) (r : ℕ) :
    Finset (TorusVertex L L) :=
  rowMajorPrefix L i \ (H ∪ torusPrefixBall ((rowMajorIndex L).symm i) r)

/-- Restore the omitted sites in row-major order. The sharp history is
active throughout this restoration. -/
def bornSparseOmittedPrefix (H : Finset (TorusVertex L L)) (i : Fin (L * L)) (r n : ℕ) :
    Finset (TorusVertex L L) :=
  (H ∪ localRowMajorPrefix i r) ∪ (bornSparseOmittedSites H i r ∩ rowMajorPrefix L n)

/-- The two-hole cross-ratio at an actual restoration step. -/
def bornSharpOrderedTailCrossRatio (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (i j : Fin (L * L)) (r : ℕ) : ℝ :=
  let F := partialContraction (bornDefectRows A H y)
  let v := (rowMajorIndex L).symm i
  let w := (rowMajorIndex L).symm j
  let U := bornSparseOmittedPrefix H i r j
  F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U))

omit [Fact (2 < L)] in
private theorem bornSparseOmittedPrefix_succ (H : Finset (TorusVertex L L))
    (i j : Fin (L * L)) (r : ℕ) :
    let w := (rowMajorIndex L).symm j
    bornSparseOmittedPrefix H i r (j.val + 1) =
      if w ∈ bornSparseOmittedSites H i r then insert w (bornSparseOmittedPrefix H i r j)
      else bornSparseOmittedPrefix H i r j := by
  intro w
  unfold bornSparseOmittedPrefix
  rw [rowMajorPrefix_succ]
  by_cases hw : w ∈ bornSparseOmittedSites H i r
  · rw [ite_eq_left hw]
    ext x
    by_cases hx : x = w <;> simp [hx, hw, w] at *
  · rw [ite_eq_right hw]
    ext x
    by_cases hx : x = w <;> simp [hx, hw, w] at *

omit [Fact (2 < L)] in
private theorem bornSparseOmittedPrefix_full (H : Finset (TorusVertex L L))
    (i : Fin (L * L)) (r : ℕ) : bornSparseOmittedPrefix H i r (L * L) = H ∪ rowMajorPrefix L i := by
  rw [bornSparseOmittedPrefix, rowMajorPrefix_full, Finset.inter_univ]
  ext x
  simp only [bornSparseOmittedSites, localRowMajorPrefix, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fact (2 < L)] in
/-- At each genuine restoration step the two holes are distinct, outside
the active set and sharp history, and separated by more than the cutoff. -/
theorem bornSparseOmittedPrefix_holes (H : Finset (TorusVertex L L)) (i j : Fin (L * L)) (r : ℕ)
    (hvH : (rowMajorIndex L).symm i ∉ H) (hw : (rowMajorIndex L).symm j ∈ bornSparseOmittedSites H i r) :
    let v := (rowMajorIndex L).symm i
    let w := (rowMajorIndex L).symm j
    let U := bornSparseOmittedPrefix H i r j
    v ≠ w ∧ v ∉ U ∧ w ∉ U ∧ H ⊆ U ∧
      (r : ℕ∞) < (torusGraph L L).edist v w := by
  intro v w U
  have hvP : v ∉ rowMajorPrefix L i := root_not_mem_rowMajorPrefix L i
  have hwP : w ∉ rowMajorPrefix L j := root_not_mem_rowMajorPrefix L j
  have hwData := Finset.mem_sdiff.mp hw
  have hwH : w ∉ H := fun h ↦ hwData.2 (Finset.mem_union_left _ h)
  have hwB : w ∉ torusPrefixBall v r := fun h ↦ hwData.2 (Finset.mem_union_right _ h)
  have hV : v ∉ bornSparseOmittedSites H i r := fun h ↦ hvP (Finset.mem_sdiff.mp h).1
  have hdist : (r : ℕ∞) < (torusGraph L L).edist v w :=
    lt_of_not_ge (fun h ↦ hwB (by simpa [torusPrefixBall] using h))
  refine ⟨fun h ↦ hvP (h ▸ hwData.1), ?_, ?_, ?_, hdist⟩
  · simp only [U, bornSparseOmittedPrefix, localRowMajorPrefix, Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨⟨hvH, fun h ↦ hvP h.1⟩, fun h ↦ hV h.1⟩
  · simp only [U, bornSparseOmittedPrefix, localRowMajorPrefix, Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨⟨hwH, fun h ↦ hwB h.2⟩, fun h ↦ hwP h.2⟩
  · exact fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx)

omit [Fact (2 < L)] in
/-- The cutoff expressed in the natural-valued distance used by the
cross-ratio decay estimate. The full coordinate rectangle is connected. -/
theorem bornSparseOmitted_dist_lt (H : Finset (TorusVertex L L)) (i j : Fin (L * L)) (r : ℕ)
    (hw : (rowMajorIndex L).symm j ∈ bornSparseOmittedSites H i r) :
    r < (torusGraph L L).dist ((rowMajorIndex L).symm i) ((rowMajorIndex L).symm j) := by
  let G := torusGraph L L
  let v := (rowMajorIndex L).symm i
  let w := (rowMajorIndex L).symm j
  let R : Finset (TorusVertex L L) := TNLean.PEPS.torusContiguousRectangle 0 0 L L
  have hMem (x : TorusVertex L L) : x ∈ R := by
    simp [R, TNLean.PEPS.mem_torusContiguousRectangle, ZMod.val_lt]
  have hConnected : (G.induce (R : Set (TorusVertex L L))).Connected :=
    TNLean.PEPS.torusGraph_rectangle_connected 0 0 L L (NeZero.pos L) (NeZero.pos L) (by simp) (by simp)
  have hReach : G.Reachable v w :=
    (hConnected ⟨v, hMem v⟩ ⟨w, hMem w⟩).map
      (SimpleGraph.Embedding.induce (G := G) (R : Set (TorusVertex L L))).toHom
  have hwB : w ∉ torusPrefixBall v r := fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
  have hdist : (r : ℕ∞) < G.edist v w :=
    lt_of_not_ge (fun h ↦ hwB (by simpa [G, torusPrefixBall] using h))
  rw [← hReach.coe_dist_eq_edist] at hdist
  exact_mod_cast hdist

omit [Fact (2 < L)] in
/-- Bound the log error of one ordinary insertion by the log cross-ratios
of the actual omitted-site restoration. -/
theorem bornSharpOrderedLocalRatio_log_abs_le_crossRatios (A : SquareTorusRows L D p)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (i : Fin (L * L)) (r : ℕ)
    (hvH : (rowMajorIndex L).symm i ∉ H)
    (hF : ∀ U, partialContraction (bornDefectRows A H y) U ≠ 0) :
    |Real.log (bornSharpOrderedLocalRatio A H y i r) - Real.log (bornSharpOrderedRatio A H y i)| ≤
      ∑ j : Fin (L * L), if (rowMajorIndex L).symm j ∈ bornSparseOmittedSites H i r then
        |Real.log (bornSharpOrderedTailCrossRatio A H y i j r)| else 0 := by
  let B := bornDefectRows A H y
  let v := (rowMajorIndex L).symm i
  let F (n : ℕ) := partialContraction B (bornSparseOmittedPrefix H i r n)
  let Fv (n : ℕ) := partialContraction B (insert v (bornSparseOmittedPrefix H i r n))
  let t (n : ℕ) := Real.log (Fv (n+1) * F n / (Fv n * F (n+1)))
  have htel := log_cross_ratio_telescoping F Fv (L * L) (fun n _ ↦ hF _) (fun n _ ↦ hF _)
  change (∑ n ∈ Finset.range (L * L), t n) = _ at htel
  rw [← Fin.sum_univ_eq_sum_range t] at htel
  have hStart : bornSparseOmittedPrefix H i r 0 = H ∪ localRowMajorPrefix i r := by
    simp [bornSparseOmittedPrefix, rowMajorPrefix_zero]
  have hExact : Real.log (Fv (L * L) / F (L * L)) = Real.log (bornSharpOrderedRatio A H y i) := by
    simp [Fv, F, bornSparseOmittedPrefix_full, bornSharpOrderedRatio, bornSparseOrderedMask, hvH, torusReadout, B, v]
  have hLocal : Real.log (Fv 0 / F 0) = Real.log (bornSharpOrderedLocalRatio A H y i r) := by
    simp [Fv, F, hStart, bornSharpOrderedLocalRatio, bornSparseOrderedLocalMask, hvH, torusReadout, B, v]
  rw [hExact, hLocal] at htel
  rw [abs_sub_comm, ← htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  let w := (rowMajorIndex L).symm j
  have hs := bornSparseOmittedPrefix_succ H i j r
  change bornSparseOmittedPrefix H i r (j.val + 1) =
    (if w ∈ bornSparseOmittedSites H i r then insert w (bornSparseOmittedPrefix H i r j)
      else bornSparseOmittedPrefix H i r j) at hs
  change |t j| ≤ if w ∈ bornSparseOmittedSites H i r then
    |Real.log (bornSharpOrderedTailCrossRatio A H y i j r)| else 0
  by_cases hw : w ∈ bornSparseOmittedSites H i r
  · simp only [t, Fv, F, hs, hw, ite_true, bornSharpOrderedTailCrossRatio]
    exact le_rfl
  · rw [ite_eq_right hw]
    have hEq : bornSparseOmittedPrefix H i r (j.val + 1) = bornSparseOmittedPrefix H i r j := by
      rw [hs, ite_eq_right hw]
    have hEqF : F (j.val + 1) = F j := congrArg (partialContraction B) hEq
    have hEqFv : Fv (j.val + 1) = Fv j := congrArg (fun U ↦ partialContraction B (insert v U)) hEq
    have hNe : Fv j * F j ≠ 0 := mul_ne_zero (hF _) (hF _)
    dsimp only [t]
    rw [hEqF, hEqFv, div_self hNe, Real.log_one, abs_zero]


end PEPSProofs.ReadoutBorn

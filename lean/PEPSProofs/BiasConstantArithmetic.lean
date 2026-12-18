import PEPSProofs.BiasConstantLogTail
import PEPSProofs.BiasConstantTransport
import PEPSProofs.TorusGuardBox
import PEPSProofs.TorusPrefixCost

/-! Counted contraction algorithm for `bias:thm:constant` in units of the
common mean. The inactive rows are all ones. The extra normalization of
the guarded contractions cancels in each local insertion ratio. -/

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_vectorOfFnM)
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

open TorusArithmetic

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- Replace every entry at an inactive site by the mean in these units. -/
def fillRows (A : SquareTorusRows L 2 2) (U : Finset (TorusVertex L L)) :
    SquareTorusRows L 2 2 :=
  fun v s i ↦ if v ∈ U then A v s i else 1

variable [Fact (2 < L)]

/-- Contracting the filled torus leaves one factor of two per edge
relative to the all-ones normalization. -/
theorem partial_fillRows (A : SquareTorusRows L 2 2) (U : Finset (TorusVertex L L)) :
    partialContraction (fillRows A U) Finset.univ = (2 : ℝ) ^ (2 * (L * L)) * productF A U := by
  have h : activityOperators (fillRows A U) Finset.univ =
      fun v ↦ if v ∈ U then activeGram A v else Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    funext v
    ext i j
    by_cases hv : v ∈ U <;> simp [activityOperators, activeGram, fillRows, hv]
  rw [partialContraction, h, productF, squareTorus_edge_card, Nat.cast_ofNat,
    two_mul (2 * (L * L)), pow_add]
  field_simp

/-- Evaluate a mask after copying its active sites and incident edges to
the torus of period `2r + 3`. All remaining sites have constant rows. -/
private def countedBall (A : SquareTorusRows L 2 2) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
  let S := torusOffsetSupport target (torusSupportOffsets root r U)
  let iso := guardedTorusSupportIso hL root target U hU
  exact torusActivityContraction (fillRows (iso.transportRows A) S) Finset.univ

omit [Fact (2 < L)] in
private theorem run_countedBall (A : SquareTorusRows L 2 2) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    (countedBall A hL root U hU).run =
      ((2 : ℝ) ^ (2 * ((2 * r + 3) * (2 * r + 3))) * productF A U,
        Multiplicative.ofAdd (torusActivityCount (2 * r + 3) 2 2)) := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  rw [countedBall, run_torusActivityContraction, partial_fillRows,
    ← productF_transport (guardedTorusSupportIso hL root (0, 0) U hU) A (by decide)]

/-- The zero-denominator branch costs one comparison and returns zero.
We charge for the division even when it is skipped. -/
private def guardedRatio (num den : Arithmetic ℝ) : Arithmetic ℝ := do
  let n ← num
  let d ← den
  WriterT.mk (if d = 0 then 0 else n / d, Multiplicative.ofAdd 2)

private theorem run_guardedRatio (num den : Arithmetic ℝ) (n d : ℝ) (kn kd : ℕ)
    (hn : num.run = (n, Multiplicative.ofAdd kn)) (hd : den.run = (d, Multiplicative.ofAdd kd)) :
    (guardedRatio num den).run = (n / d, Multiplicative.ofAdd (kn + kd + 2)) := by
  have h : (if d = 0 then 0 else n / d) = n / d := by split <;> simp_all
  simp only [guardedRatio, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, hn, hd,
    WriterT.run_mk, h]
  refine Prod.ext rfl ?_
  change kn + (kd + 2) = kn + kd + 2
  omega

private def countedInsertion (A : SquareTorusRows L 2 2) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ :=
  guardedRatio
    (countedBall A hL root (insert root U) (Finset.insert_subset (by simp [torusPrefixBall]) hU))
    (countedBall A hL root U hU)

omit [Fact (2 < L)] in
private theorem run_countedInsertion (A : SquareTorusRows L 2 2) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    (countedInsertion A hL root U hU).run =
      (insertion (productF A) root U,
        Multiplicative.ofAdd (2 * torusActivityCount (2 * r + 3) 2 2 + 2)) := by
  have hi : insert root U ⊆ torusPrefixBall root r :=
    Finset.insert_subset (by simp [torusPrefixBall]) hU
  rw [countedInsertion, run_guardedRatio _ _ _ _ _ _
    (run_countedBall A hL root (insert root U) hi) (run_countedBall A hL root U hU),
    mul_div_mul_left _ _ (by positivity), insertion, two_mul (torusActivityCount _ _ _)]

private theorem guardFits {L r : ℕ} [Fact (2 < L)] (h : useLocalPrefix L r = true) :
    2 * r + 3 ≤ L := by
  have hL : 2 < L := Fact.out
  simp only [useLocalPrefix, decide_eq_true_eq] at h
  omega

/-- The full sweep already includes one factor per edge. Restoring the
remaining factor `8^(L*L)` gives the same scale as the local product. -/
private theorem fullScale (A : SquareTorusRows L 2 2) :
    (8 : ℝ) ^ (L * L) * partialContraction A Finset.univ =
      32 ^ (L * L) * productF A Finset.univ := by
  have h := partial_fillRows A Finset.univ
  have hfill : fillRows A Finset.univ = A := by
    funext v s i
    simp [fillRows]
  rw [hfill] at h
  rw [h, ← mul_assoc, pow_mul (2 : ℝ), ← mul_pow]
  norm_num

private def countedPrefix (A : SquareTorusRows L 2 2) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (i : Fin (L * L)) : Arithmetic ℝ :=
  countedInsertion A hL ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)
    Finset.inter_subset_right

/-- For `4r < L` use two guarded sweeps per insertion. Otherwise use one
full sweep. The power and the final multiplication are counted in both cases. -/
def countedEstimate (A : SquareTorusRows L 2 2) (r : ℕ) : Arithmetic ℝ :=
  if h : useLocalPrefix L r then do
    let scale ← realPower 32 (L * L)
    let ratios ← Vector.ofFnM (countedPrefix A (guardFits h))
    let z ← realProduct ratios.toList
    WriterT.mk (scale * z, Multiplicative.ofAdd 1)
  else do
    let scale ← realPower 8 (L * L)
    let z ← torusActivityContraction A Finset.univ
    WriterT.mk (scale * z, Multiplicative.ofAdd 1)

/-- Arithmetic cost of the chosen sweep at the supplied radius. -/
def estimateCount (L r : ℕ) : ℕ :=
  let N := L * L
  N + (if useLocalPrefix L r then N * (2 * torusActivityCount (2 * r + 3) 2 2 + 2) + N
    else torusActivityCount L 2 2) + 1

theorem run_countedEstimate (A : SquareTorusRows L 2 2) (r : ℕ) :
    (countedEstimate A r).run =
      (estimate (productF A) (32 ^ (L * L)) r, Multiplicative.ofAdd (estimateCount L r)) := by
  by_cases h : useLocalPrefix L r = true
  · have hv := run_vectorOfFnM (countedPrefix A (guardFits h))
      (fun i ↦ insertion (productF A) ((rowMajorIndex L).symm i) (localRowMajorPrefix i r))
      (fun i ↦ run_countedInsertion A (guardFits h) ((rowMajorIndex L).symm i)
        (localRowMajorPrefix i r) Finset.inter_subset_right)
    simp only [countedEstimate, dite_eq_left h, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      run_realPower, hv, Vector.toList_ofFn, run_realProduct, List.length_ofFn, Fin.prod_ofFn,
      WriterT.run_mk, estimate, estimateCount, ite_eq_left h]
    apply Prod.ext rfl
    let k := 2 * torusActivityCount (2 * r + 3) 2 2 + 2
    change L * L + (L * L * k + (L * L + 1)) = L * L + (L * L * k + L * L) + 1
    omega
  · simp only [countedEstimate, dite_eq_right h, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      run_realPower, run_torusActivityContraction, WriterT.run_mk, fullScale,
      estimate, estimateCount, ite_eq_right h]
    apply Prod.ext rfl
    change L * L + (torusActivityCount L 2 2 + 1) = L * L + torusActivityCount L 2 2 + 1
    omega

/-- The scale takes a single power, so the general two-power estimate
bounds the total cost for either choice of sweep. -/
theorem estimateCount_le {L : ℕ} (hL : 0 < L) (r : ℕ) :
    estimateCount L r ≤ 39 * (L * L) * 2 ^ (32 * r + 32) := by
  refine le_trans ?_ (torusEstimateCount_le (p := 2) hL (le_refl 2) r)
  dsimp only [estimateCount, torusEstimateCount]
  split
  · simp only [Nat.mul_add, Nat.mul_one, Nat.mul_two]
    omega
  · omega

end PEPSProofs.BiasConstant

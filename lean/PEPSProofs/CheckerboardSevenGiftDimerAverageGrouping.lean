import PEPSProofs.CheckerboardSevenGiftDimerAverage
import Mathlib.Data.List.Dedup

/-! Removing fixed-point cycles and collecting equal cycle multisets
before evaluating the rational dimer spectral table. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Equal multisets of nontrivial cycles have a single table key.
Fixed points do not change the normalized trace product. -/
def dimerReducedCycleKey (orders : List ℕ) : List ℕ :=
  (orders.filter (fun j ↦ j != 1)).mergeSort (fun i j ↦ j ≤ i)

private def dimerBellKeyWeight (rows : List (List ℕ × ℚ)) (key : List ℕ) : ℚ :=
  (rows.map fun r ↦ if dimerReducedCycleKey r.1 = key then r.2 else 0).sum

/-- Evaluate each nontrivial cycle multiset once and reuse its two
spectral expectations across all Bell compositions. -/
def dimerGroupedBellTable (a D b K c k : ℕ) : ℚ :=
  let rows := dimerBellCycleRows a k
  let keys := (rows.map fun r ↦ dimerReducedCycleKey r.1).dedup
  (keys.map fun key ↦
    dimerBellKeyWeight rows key * (dimerWishartTraceTable D b key * dimerWishartTraceTable K c key)).sum

noncomputable section

private theorem dimerNormalized_trace_ae_one {D b : ℕ} (hD : 0 < D) (hb : 0 < b) :
    ∀ᵐ x : Sample (Fin b × Fin D) ∂law (Fin b × Fin D), (normalizedGaussianWishart x).trace.re = 1 := by
  let i : Fin D := ⟨0, hD⟩
  have hP := (measurePreserving_eval (fun _ : Fin D ↦ law (Fin b)) i).comp
    (gaussianArrayColumns_measurePreserving b)
  have hX := hP.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos hb)
  filter_upwards [hX] with x hx
  have hTr : 0 < (gaussianProbeMatrix x).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · unfold gaussianColumnMean gaussianColumnEnergy
      positivity
    · exact div_pos hx (by exact_mod_cast hb)
  rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    inv_mul_cancel₀ hTr.ne']

private theorem dimerTraceProduct_filter_ne_one {D : ℕ} (orders : List ℕ)
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.trace.re = 1) :
    dimerTraceProduct (orders.filter fun j ↦ j != 1) A = dimerTraceProduct orders A := by
  induction orders with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : j = 1
    · subst j
      simpa only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        dimerTraceProduct, List.map_cons, List.prod_cons, pow_one, hA, one_mul] using ih
    · have hf : (j != 1) = true := bne_iff_ne.mpr hj
      rw [List.filter_cons, ite_eq_left hf]
      unfold dimerTraceProduct at ih ⊢
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]

private theorem dimerTraceProduct_reduced_eq {D : ℕ} (orders : List ℕ)
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.trace.re = 1) :
    dimerTraceProduct (dimerReducedCycleKey orders) A = dimerTraceProduct orders A := by
  unfold dimerReducedCycleKey
  have hSorted := (List.mergeSort_perm (orders.filter fun j ↦ j != 1) (fun i j ↦ j ≤ i)).map
    (fun n ↦ (A ^ n).trace.re)
  exact hSorted.prod_eq.trans (dimerTraceProduct_filter_ne_one orders A hA)

/-- Dropping the unit cycles and sorting preserves every rational entry
of the native normalized spectral table. -/
theorem dimerWishartTraceTable_reduced_eq {D b : ℕ} (hD : 0 < D) (hDb : D ≤ b)
    (orders : List ℕ) (hPos : ∀ j ∈ orders, 0 < j) :
    dimerWishartTraceTable D b (dimerReducedCycleKey orders) = dimerWishartTraceTable D b orders := by
  have hPos' (j : ℕ) (hj : j ∈ dimerReducedCycleKey orders) : 0 < j := by
    have hF := (List.mergeSort_perm (orders.filter fun j ↦ j != 1) (fun i j ↦ j ≤ i)).mem_iff.mp hj
    exact hPos j (List.mem_filter.mp hF).1
  have hA := (dimerWishartTraceTable_eq_ordered_integral hD hDb (dimerReducedCycleKey orders) hPos').2
  have hB := (dimerWishartTraceTable_eq_ordered_integral hD hDb orders hPos).2
  have h := integral_congr_ae ((dimerNormalized_trace_ae_one hD (hD.trans_le hDb)).mono
    fun x hx ↦ dimerTraceProduct_reduced_eq orders (normalizedGaussianWishart x) hx)
  rw [hA, hB] at h
  exact_mod_cast h

private theorem dimerBellKeyWeight_sum (rows : List (List ℕ × ℚ)) (keys : Finset (List ℕ))
    (h : ∀ r ∈ rows, dimerReducedCycleKey r.1 ∈ keys) (F : List ℕ → ℚ) :
    (∑ key ∈ keys, dimerBellKeyWeight rows key * F key) =
      (rows.map fun r ↦ r.2 * F (dimerReducedCycleKey r.1)).sum := by
  induction rows with
  | nil => simp [dimerBellKeyWeight]
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self ..)
    have hTail (t) (ht : t ∈ rs) := h t (List.mem_cons_of_mem r ht)
    simp only [dimerBellKeyWeight, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at ih ⊢
    rw [ih hTail, Finset.sum_eq_single (dimerReducedCycleKey r.1)]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · exact fun hn ↦ False.elim (hn hr)

/-- The grouped evaluator computes the same Gaussian expectation as
the original Bell table. -/
theorem dimerGroupedBellTable_eq {D b K c : ℕ} (hD : 0 < D) (hDb : D ≤ b) (hK : 0 < K)
    (hKc : K ≤ c) (a k : ℕ) :
    dimerGroupedBellTable a D b K c k = dimerAveragedBellTable a D b K c k := by
  let rows := dimerBellCycleRows a k
  let keys := (rows.map fun r ↦ dimerReducedCycleKey r.1).dedup
  let F (key : List ℕ) := dimerWishartTraceTable D b key * dimerWishartTraceTable K c key
  change (keys.map (fun q ↦ dimerBellKeyWeight rows q * F q)).sum =
    (rows.map (fun r ↦ r.2 * dimerWishartTraceTable D b r.1 * dimerWishartTraceTable K c r.1)).sum
  have hKeys : keys.Nodup := List.nodup_dedup _
  have hContains (r : List ℕ × ℚ) (hr : r ∈ rows) : dimerReducedCycleKey r.1 ∈ keys.toFinset := by
    rw [List.mem_toFinset]
    unfold keys
    rw [List.mem_dedup]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [← List.sum_toFinset _ hKeys, dimerBellKeyWeight_sum rows keys.toFinset hContains F]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid a k r hr).2
  unfold F
  rw [dimerWishartTraceTable_reduced_eq hD hDb r.1 hp, dimerWishartTraceTable_reduced_eq hK hKc r.1 hp, mul_assoc]

#print axioms dimerWishartTraceTable_reduced_eq
#print axioms dimerGroupedBellTable_eq

end

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

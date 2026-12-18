import PEPSProofs.CheckerboardSevenGiftDimerRecurrence
import PEPSProofs.ReadoutDeletionEightPartitionList

/-! Executable rational spectral table for products of trace powers
of the native normalized dimer covariance. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open TensorPower PermutationRepresentation
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.EightDimerCertificate (partitions mem_partitions nodup_partitions ofFn_mem_partitions)

private def spectralRow {D : ℕ} (xs : List ℕ) (j : Fin D) : ℕ := xs[j.val]?.getD 0

/-- The integer Vandermonde product on the shifted padded partition. -/
def dimerTraceVandermonde {D : ℕ} (p : Fin D → ℕ) : ℕ :=
  ∏ ij ∈ Partition.rowPairs D, (Partition.shiftedPart p ij.1 - Partition.shiftedPart p ij.2)

private def dimerTraceWeylDenominator (D : ℕ) : ℕ :=
  ∏ ij ∈ Partition.rowPairs D, (ij.2.val - ij.1.val)

private def dimerTraceContents {D : ℕ} (b : ℕ) (p : Fin D → ℕ) : ℕ :=
  ∏ i : Fin D, (b - i.val).ascFactorial (p i)

/-- One partition's exact rational contribution to the mixed trace
moment, using the executable character recurrence. -/
def dimerTraceTableTerm {D : ℕ} (b : ℕ) (orders : List ℕ) (p : Fin D → ℕ) : ℚ :=
  (dimerCharacterRecurrence (Partition.shiftedPart (0 : Fin D → ℕ)) orders
    (Partition.shiftedPart p) : ℚ) * dimerTraceContents b p * dimerTraceVandermonde p /
    dimerTraceWeylDenominator D

/-- Exact rational expectation of a normalized Wishart trace product
at the given cycle lengths. Intended dimensions satisfy `0 < D ≤ b`. -/
def dimerWishartTraceTable (D b : ℕ) (orders : List ℕ) : ℚ :=
  (((partitions D orders.sum orders.sum).map fun xs ↦ dimerTraceTableTerm b orders (spectralRow xs : Fin D → ℕ)).sum) /
    ((b * D).ascFactorial orders.sum : ℚ)

noncomputable section

private theorem spectralRow_ofFn {D : ℕ} (p : Fin D → ℕ) : spectralRow (List.ofFn p) = p := by
  funext i
  simp only [spectralRow, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem dimerTraceWeyl_cast {D : ℕ} {p : Fin D → ℕ} (hp : Antitone p) :
    (dimerTraceVandermonde p : ℝ) / (dimerTraceWeylDenominator D : ℝ) = Partition.weylFormula p := by
  unfold dimerTraceVandermonde dimerTraceWeylDenominator Partition.weylFormula
  push_cast
  have hs := (Partition.strictAnti_shiftedPart hp).antitone
  have hN : (∏ ij ∈ Partition.rowPairs D, ((Partition.shiftedPart p ij.1 -
      Partition.shiftedPart p ij.2 : ℕ) : ℝ)) =
    ∏ ij ∈ Partition.rowPairs D, ((Partition.shiftedPart p ij.1 : ℝ) - Partition.shiftedPart p ij.2) := by
    refine Finset.prod_congr rfl fun ij hij ↦ ?_
    exact Nat.cast_sub (hs (Finset.mem_filter.mp hij).2.le)
  have hD : (∏ ij ∈ Partition.rowPairs D, ((ij.2.val - ij.1.val : ℕ) : ℝ)) =
      ∏ ij ∈ Partition.rowPairs D, ((ij.2 : ℝ) - ij.1) := by
    refine Finset.prod_congr rfl fun ij hij ↦ ?_
    exact Nat.cast_sub (Finset.mem_filter.mp hij).2.le
  rw [hN, hD, Finset.prod_div_distrib]

private theorem dimerTraceTableTerm_cast {D : ℕ} (b : ℕ) (orders : List ℕ)
    {p : Fin D → ℕ} (hp : Antitone p) :
    (dimerTraceTableTerm b orders p : ℝ) =
      (dimerCharacterRecurrence (Partition.shiftedPart (0 : Fin D → ℕ)) orders
        (Partition.shiftedPart p) : ℝ) *
      (∏ i : Fin D, ((b - i.val).ascFactorial (p i) : ℝ)) *
      Partition.weylFormula p := by
  unfold dimerTraceTableTerm
  push_cast
  rw [mul_div_assoc, dimerTraceWeyl_cast hp, dimerTraceContents, Nat.cast_prod]

private theorem dimerTrace_sum_eq_list {D k : ℕ} (F : (Fin D → ℕ) → ℚ) :
    (∑ p ∈ Partition.padded D k, F p) =
      ((partitions D k k).map (fun xs ↦ F (spectralRow xs))).sum := by
  classical
  rw [← List.sum_toFinset _ (nodup_partitions D k k)]
  refine Finset.sum_bij (fun p _ ↦ List.ofFn p) ?_ ?_ ?_ ?_
  · intro p hp
    exact List.mem_toFinset.mpr ((ofFn_mem_partitions p).mpr hp)
  · intro p _ q _ h
    exact List.ofFn_injective h
  · intro xs hx
    have hx' := List.mem_toFinset.mp hx
    have hlen := (mem_partitions.mp hx').1
    let p (i : Fin D) := xs.get (Fin.cast hlen.symm i)
    have hP : List.ofFn p = xs := (List.ofFn_congr hlen xs.get).symm.trans (List.ofFn_get xs)
    exact ⟨p, (ofFn_mem_partitions p).mp (hP.symm ▸ hx'), hP⟩
  · intro p hp
    rw [spectralRow_ofFn]

/-- The finite rational table evaluates the exact native Gaussian
mixed trace moment for the cycles of the supplied replica permutation. -/
theorem dimerWishartTraceTable_eq_integral {D b k : ℕ} (hD : 0 < D) (hDb : D ≤ b)
    (σ : Equiv.Perm (Fin k)) (orders : List ℕ) (hk : orders.sum = k)
    (hOrders : (orders : Multiset ℕ) =
      (Finset.univ : Finset (ReplicaCycles σ)).val.map replicaCycleLength) :
    (∫ x : Sample (Fin b × Fin D), (∏ c : ReplicaCycles σ,
      (normalizedGaussianWishart x ^ replicaCycleLength c).trace.re) ∂law (Fin b × Fin D)) =
      (dimerWishartTraceTable D b orders : ℝ) := by
  classical
  rw [normalizedWishart_internalTracePowers_integral (hD.trans_le hDb) hD σ]
  unfold dimerWishartTraceTable
  rw [hk, Rat.cast_div, Rat.cast_natCast, ← dimerTrace_sum_eq_list, Rat.cast_sum, Complex.re_sum]
  congr 1
  let F (p : Fin D → ℕ) : ℝ := (dimerTraceTableTerm b orders p : ℝ)
  have hCast (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows D l) :
      (fixScalar b l * (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
          multiplicity (copyPerm (Fin D) k) l).re = F (part D l) := by
    unfold F
    rw [wishart_fixScalar_eq_content_of_rows hDb l hl,
      wishartCharacter_eq_dimerCharacterRecurrence σ l hl orders hOrders,
      dimerTraceTableTerm_cast b orders (antitone_part l)]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_prod,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [multiplicity_eq_weylFormula l hl]
    ring
  have hRestrict :
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)),
        (fixScalar b l * (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
          multiplicity (copyPerm (Fin D) k) l).re) =
      ∑ l : IrrepLabel (Equiv.Perm (Fin k)), if HasRows D l then F (part D l) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : HasRows D l
    · simp only [ite_eq_left hl, hCast l hl]
    · simp only [ite_eq_right hl, multiplicity_eq_zero_of_not_hasRows hl, Nat.cast_zero, mul_zero, Complex.zero_re]
  rw [hRestrict, ← Finset.sum_filter]
  refine Finset.sum_bij (fun l _ ↦ part D l) ?_ ?_ ?_ ?_
  · intro l hl
    exact Partition.mem_padded.mpr ⟨antitone_part l, sum_part (Finset.mem_filter.mp hl).2⟩
  · intro l hl j hj heq
    exact hasRows_iff_part (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hj).2 heq
  · intro p hp
    obtain ⟨hpM, hpS⟩ := Partition.mem_padded.mp hp
    obtain ⟨l, hl, h⟩ := exists_part_eq hpM hpS
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩, h⟩
  · intro l hl
    rfl

#print axioms dimerWishartTraceTable_eq_integral

end

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

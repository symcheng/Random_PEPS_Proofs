import PEPSProofs.ReadoutDeletionEightWishartContent
import QICLean.Representation.WeylCharacter

/-! The Schur sector sum as a sum indexed by padded partitions. -/

open Matrix Finset TensorPower PermutationRepresentation MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def wishartLabelPartitionEquiv (D k : ℕ) :
    {l : IrrepLabel (Equiv.Perm (Fin k)) // HasRows D l} ≃ Partition.padded D k :=
  Equiv.ofBijective (fun l ↦ ⟨part D l.val, Partition.mem_padded.mpr ⟨antitone_part _, sum_part l.property⟩⟩)
    ⟨fun l l' h ↦ Subtype.ext (hasRows_iff_part l.property l'.property (congrArg Subtype.val h)),
      fun p ↦ by
        obtain ⟨hp, hs⟩ := Partition.mem_padded.mp p.property
        obtain ⟨l, hl, he⟩ := exists_part_eq hp hs
        exact ⟨⟨l, hl⟩, Subtype.ext he⟩⟩

/-- Each partition summand is the product of the Weyl and hook
dimensions and the two column content products. -/
def wishartPartitionWeight {D : ℕ} (a b : ℕ) (p : Fin D → ℕ) : ℝ :=
  Partition.weylFormula p * Partition.hookFormula p *
    (∏ i : Fin D, ((a - i.val).ascFactorial (p i) : ℝ)) *
    (∏ i : Fin D, ((b - i.val).ascFactorial (p i) : ℝ))

/-- The real Schur sector trace equals the weighted sum over padded
partitions in the virtual dimension. -/
theorem wishart_schur_sum_eq_padded {a b D k : ℕ} (ha : D ≤ a) (hb : D ≤ b) :
    (∑ l : IrrepLabel (Equiv.Perm (Fin k)),
      fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l)).re =
    ∑ p ∈ Partition.padded D k, wishartPartitionWeight a b p := by
  classical
  let F (l : IrrepLabel (Equiv.Perm (Fin k))) :=
    (fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l)).re
  let E := wishartLabelPartitionEquiv D k
  have hRestrict :
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)), F l) =
        ∑ l : {l : IrrepLabel (Equiv.Perm (Fin k)) // HasRows D l}, F l.val := by
    rw [← sum_subtype (univ.filter (fun l : IrrepLabel (Equiv.Perm (Fin k)) ↦ HasRows D l))
      (fun l ↦ by simp) F, sum_filter]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : HasRows D l
    · rw [ite_eq_left hl]
    · simp only [F, multiplicity_eq_zero_of_not_hasRows hl, Nat.cast_zero, mul_zero, Complex.zero_re,
        ite_eq_right hl]
  have hF (l : {l : IrrepLabel (Equiv.Perm (Fin k)) // HasRows D l}) :
      F l.val = wishartPartitionWeight a b (E l).val := by
    have hm := multiplicity_eq_weylFormula l.val l.property
    have hd := dim_eq_hookFormula_of_rows l.val l.property
    change F l.val = wishartPartitionWeight a b (part D l.val)
    unfold F wishartPartitionWeight
    rw [wishart_fixScalar_eq_content_of_rows ha l.val l.property,
      wishart_fixScalar_eq_content_of_rows hb l.val l.property]
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hm, hd]
    ac_rfl
  rw [Complex.re_sum]
  change (∑ l, F l) = _
  rw [hRestrict]
  simp_rw [hF]
  exact (E.sum_comp (fun p : Partition.padded D k ↦ wishartPartitionWeight a b p.val)).trans
    (Finset.sum_coe_sort _ _)

/-- The normalized Wishart positive moments have the partition formula
of the dimer certificate, with integer rising-factorial denominator. -/
theorem gaussianWishartAngular_padded_nat_lintegral {a b D : ℕ}
    (hD : 0 < D) (ha : D ≤ a) (hb : D ≤ b) (k : ℕ) :
    (∫⁻ z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D),
        ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / D) ^ k)
      ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D))) =
      ENNReal.ofReal ((∑ p ∈ Partition.padded D k, wishartPartitionWeight a b p) /
        ((a * D).ascFactorial k * (b * D).ascFactorial k : ℕ)) := by
  rw [gaussianWishartAngular_normalized_nat_lintegral (hD.trans_le ha) (hD.trans_le hb) hD k,
    wishart_schur_sum_eq_padded ha hb, wishartGammaRatio_eq_ascFactorial (Nat.mul_pos (hD.trans_le ha) hD),
    wishartGammaRatio_eq_ascFactorial (Nat.mul_pos (hD.trans_le hb) hD), Nat.cast_mul]

end PEPSProofs.ReadoutBorn

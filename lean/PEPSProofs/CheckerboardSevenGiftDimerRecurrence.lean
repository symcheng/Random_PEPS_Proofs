import PEPSProofs.CheckerboardSevenGiftDimerCharacter

/-! Exact integer coefficient recursion for the characters in the
gifted-dimer normalized Wishart moment. -/

open Matrix TensorPower PermutationRepresentation MvPolynomial
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Coefficients of an alternant times successive power sums. Reading
one cycle decreases one nonnegative exponent by that cycle length. -/
def dimerCharacterRecurrence {D : ℕ} (α : Fin D → ℕ) :
    List ℕ → (Fin D → ℕ) → ℤ
  | [], m => ∑ π : Equiv.Perm (Fin D), if α ∘ π.symm = m then (Equiv.Perm.sign π : ℤ) else 0
  | r :: rs, m => ∑ j : Fin D, if r ≤ m j then
      dimerCharacterRecurrence α rs (Function.update m j (m j - r)) else 0

noncomputable section

private abbrev exponentIndex {D : ℕ} (a : Fin D → ℕ) : Fin D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private theorem exponentIndex_apply {D : ℕ} (a : Fin D → ℕ) (i : Fin D) :
    exponentIndex a i = a i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply a) i

private theorem exponentIndex_sub_single {D : ℕ} (a : Fin D → ℕ) (j : Fin D) (r : ℕ) :
    exponentIndex a - Finsupp.single j r = exponentIndex (Function.update a j (a j - r)) := by
  ext i
  simp only [Finsupp.tsub_apply, exponentIndex_apply]
  by_cases h : i = j
  · subst i; simp
  · rw [Finsupp.single_eq_of_ne h, tsub_zero, Function.update_of_ne h]

private theorem prod_X_pow_permuted {D : ℕ} {R : Type*} [CommSemiring R] (α : Fin D → ℕ)
    (π : Equiv.Perm (Fin D)) :
    (∏ i, MvPolynomial.X (π i) ^ α i : MvPolynomial (Fin D) R) =
      MvPolynomial.monomial (exponentIndex (α ∘ π.symm)) 1 := by
  have h : (∏ i, MvPolynomial.X (π i) ^ α i : MvPolynomial (Fin D) R) =
      ∏ i, MvPolynomial.X i ^ (α ∘ π.symm) i :=
    Fintype.prod_equiv π _ _ fun i ↦ by simp
  have hExp : (∑ j : Fin D, Finsupp.single j ((α ∘ π.symm) j)) = exponentIndex (α ∘ π.symm) := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.finsetSum_apply, exponentIndex_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h]
  simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one, hExp]

/-- The integer recurrence evaluates exactly the requested coefficient
of the alternant times the listed cycle power sums. -/
theorem dimerCharacterRecurrence_eq_coeff {D : ℕ} (α : Fin D → ℕ) (orders : List ℕ)
    (m : Fin D → ℕ) :
    (dimerCharacterRecurrence α orders m : ℂ) =
      (wishartPolynomialAlternant α *
        (orders.map (fun r ↦ ∑ j : Fin D, MvPolynomial.X j ^ r)).prod).coeff (exponentIndex m) := by
  classical
  induction orders generalizing m with
  | nil =>
    simp only [dimerCharacterRecurrence, List.map_nil, List.prod_nil, mul_one, wishartPolynomialAlternant,
      MvPolynomial.coeff_sum, Int.cast_sum, apply_ite Int.cast]
    simp_rw [prod_X_pow_permuted, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      EmbeddingLike.apply_eq_iff_eq]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    split_ifs <;> simp
  | cons r rs ih =>
    let P : MvPolynomial (Fin D) ℂ := wishartPolynomialAlternant α *
      (rs.map (fun r ↦ ∑ j : Fin D, MvPolynomial.X j ^ r)).prod
    have hP : wishartPolynomialAlternant α * ((∑ j : Fin D, MvPolynomial.X j ^ r) *
          (rs.map (fun r ↦ ∑ j : Fin D, MvPolynomial.X j ^ r)).prod) =
        P * ∑ j : Fin D, MvPolynomial.X j ^ r := by
      unfold P
      ac_rfl
    simp only [List.map_cons, List.prod_cons, dimerCharacterRecurrence, Int.cast_sum, apply_ite Int.cast,
      Int.cast_zero]
    rw [hP, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one, exponentIndex_sub_single]
    have h : Finsupp.single j r ≤ exponentIndex m ↔ r ≤ m j := by
      rw [Finsupp.single_le_iff, exponentIndex_apply]
    by_cases hj : r ≤ m j
    · rw [ite_eq_left hj, ite_eq_left (h.mpr hj)]
      exact ih _
    · rw [ite_eq_right hj, ite_eq_right (fun hj' ↦ hj (h.mp hj'))]

/-- The original character in the Schur sector is the integer
recurrence applied to any list of the actual permutation's cycle
lengths, including singleton cycles. -/
theorem wishartCharacter_eq_dimerCharacterRecurrence {D k : ℕ}
    (σ : Equiv.Perm (Fin k)) (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows D l)
    (orders : List ℕ)
    (hOrders : (orders : Multiset ℕ) =
      (Finset.univ : Finset (ReplicaCycles σ)).val.map replicaCycleLength) :
    (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace =
      (dimerCharacterRecurrence (Partition.shiftedPart (0 : Fin D → ℕ)) orders
        (Partition.shiftedPart (part D l)) : ℂ) := by
  rw [wishartCharacter_eq_cycleAlternantCoefficient σ l hl, dimerCharacterRecurrence_eq_coeff]
  unfold wishartCycleAlternantPolynomial
  let F (r : ℕ) : MvPolynomial (Fin D) ℂ := ∑ j, MvPolynomial.X j ^ r
  have h : (orders.map F).prod = ∏ c : ReplicaCycles σ, F (replicaCycleLength c) := by
    change (Multiset.map F (orders : Multiset ℕ)).prod = _
    rw [hOrders, Multiset.map_map]
    rfl
  change _ = (wishartPolynomialAlternant _ * (orders.map F).prod).coeff _
  rw [h]

#print axioms dimerCharacterRecurrence_eq_coeff
#print axioms wishartCharacter_eq_dimerCharacterRecurrence

end

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

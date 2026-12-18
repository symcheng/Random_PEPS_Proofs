import PEPSProofs.ReadoutWickMoments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-! The complex Gaussian Wick expansion as a sum over permutations. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

private def wickMultiplicity (a : J → I) (i : I) : ℕ := Fintype.card {j : J // a j = i}

private theorem wickProduct_group (a : J → I) (z : I → ℂ) :
    (∏ j, z (a j)) = ∏ i, z i ^ wickMultiplicity a i := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := a) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ z (a j))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [wickMultiplicity, Fintype.card_subtype, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun j hj ↦ congrArg z (Finset.mem_filter.mp hj).2

private def wickMatchingEquiv {K : Type*} (a : J → I) (b : K → I) :
    {π : J ≃ K // ∀ j, b (π j) = a j} ≃ (∀ i, {j // a j = i} ≃ {j // b j = i}) where
  toFun π i :=
    { toFun := fun j ↦ ⟨π.val j.val, (π.property j.val).trans j.property⟩
      invFun := fun j ↦ ⟨π.val.symm j.val, by rw [← π.property, Equiv.apply_symm_apply]; exact j.property⟩
      left_inv := fun j ↦ Subtype.ext (π.val.symm_apply_apply j.val)
      right_inv := fun j ↦ Subtype.ext (π.val.apply_symm_apply j.val) }
  invFun η := ⟨Equiv.ofFiberEquiv η, Equiv.ofFiberEquiv_map η⟩
  left_inv π := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv η := funext fun i ↦ Equiv.ext fun j ↦ Subtype.ext (by
    change (η (a j.val) ⟨j.val, rfl⟩).val = (η i j).val
    cases j
    subst i
    rfl)

variable [DecidableEq J]

private theorem wickMatching_count {K : Type*} [Fintype K] [DecidableEq K] (a : J → I) (b : K → I) :
    (Fintype.card {π : J ≃ K // ∀ j, b (π j) = a j} : ℂ) =
      ∏ i, if wickMultiplicity a i = wickMultiplicity b i then
        ((wickMultiplicity a i).factorial : ℂ) else 0 := by
  classical
  rw [Fintype.card_congr (wickMatchingEquiv a b)]
  by_cases h : ∀ i, wickMultiplicity a i = wickMultiplicity b i
  · simp only [h, ite_true, Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← h i]
    exact_mod_cast Fintype.card_equiv (Fintype.equivOfCardEq (h i))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hEmpty : IsEmpty (∀ i, {j : J // a j = i} ≃ {j : K // b j = i}) :=
      ⟨fun e ↦ hi (Fintype.card_congr (e i))⟩
    rw [Fintype.card_eq_zero_iff.mpr hEmpty, Nat.cast_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [DecidableEq J] in
private theorem wickCoordinate_product_by_multiplicity {K : Type*} [Fintype K]
    (a : J → I) (b : K → I) (x : Sample I) :
    (∏ j, coordinate (a j) x) * (∏ k, conj (coordinate (b k) x)) =
      ∏ i, coordinate i x ^ wickMultiplicity a i * conj (coordinate i x) ^ wickMultiplicity b i := by
  rw [Finset.prod_mul_distrib,
    wickProduct_group a (fun i ↦ coordinate i x), wickProduct_group b (fun i ↦ conj (coordinate i x))]

/-- Wick matching between independently chosen ket and bra sets. For
unequal cardinalities the sum is empty. -/
theorem wickCoordinate_matching_moment {K : Type*} [Fintype K] [DecidableEq K]
    (a : J → I) (b : K → I) :
    (∫ x, (∏ j, coordinate (a j) x) * (∏ k, conj (coordinate (b k) x)) ∂law I) =
      ∑ π : J ≃ K, if ∀ j, b (π j) = a j then (1 : ℂ) else 0 := by
  classical
  simp_rw [wickCoordinate_product_by_multiplicity a b]
  rw [wickCoordinate_joint_moment, ← wickMatching_count a b, Fintype.card_subtype, Finset.sum_boole]

/-- For any two lists of coordinate indices, Wick's formula is the sum of the
permutation contractions with matching complex and conjugate entries. -/
theorem wickCoordinate_permutation_moment (a b : J → I) :
    (∫ x, ∏ j, coordinate (a j) x * conj (coordinate (b j) x) ∂law I) =
      ∑ π : Equiv.Perm J, if ∀ j, b (π j) = a j then (1 : ℂ) else 0 := by
  simp_rw [Finset.prod_mul_distrib]
  exact wickCoordinate_matching_moment a b

omit [DecidableEq J] in
theorem wickCoordinate_matching_integrable {K : Type*} [Fintype K] (a : J → I) (b : K → I) :
    Integrable (fun x ↦ (∏ j, coordinate (a j) x) * (∏ k, conj (coordinate (b k) x))) (law I) := by
  simp_rw [wickCoordinate_product_by_multiplicity a b]
  exact wickCoordinate_joint_integrable (wickMultiplicity a) (wickMultiplicity b)

omit [DecidableEq J] in
theorem wickCoordinate_permutation_integrable (a b : J → I) :
    Integrable (fun x ↦ ∏ j, coordinate (a j) x * conj (coordinate (b j) x)) (law I) := by
  simp_rw [Finset.prod_mul_distrib]
  exact wickCoordinate_matching_integrable a b

end PEPSProofs.ReadoutBorn

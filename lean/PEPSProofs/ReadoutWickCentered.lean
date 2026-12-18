import PEPSProofs.ReadoutWickPermutation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Finite

/-! Subtracting the mean of each Gaussian pair cancels exactly the permutations
with at least one fixed label. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The covariance of two canonical coordinates. -/
def wickDelta (a b : I) : ℂ := if b = a then 1 else 0

/-- The contraction imposed on the coordinate indices by a Wick permutation. -/
def wickMatchingWeight (a b : J → I) (π : Equiv.Perm J) : ℂ :=
  ∏ j, wickDelta (a j) (b (π j))

omit [Fintype I] [DecidableEq J] in
theorem wickMatchingWeight_eq_ite (a b : J → I) (π : Equiv.Perm J) :
    wickMatchingWeight a b π = if ∀ j, b (π j) = a j then 1 else 0 := by
  simp only [wickMatchingWeight, wickDelta, Fintype.prod_ite_zero, Finset.prod_const_one]

noncomputable def wickPermSupportedEquiv (S : Finset J) :
    Equiv.Perm S ≃ {π : Equiv.Perm J // π.support ⊆ S} where
  toFun π := ⟨Equiv.Perm.ofSubtype π, fun _ hj ↦ (Equiv.Perm.mem_support_ofSubtype _ π).mp hj |>.1⟩
  invFun π := π.val.subtypePerm (Equiv.Perm.isInvariant_of_support_le π.property)
  left_inv π := Equiv.Perm.subtypePerm_ofSubtype π
  right_inv π := Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm _
    (fun _ hj ↦ π.property (Equiv.Perm.mem_support.mpr hj)))

omit [Fintype I] in
/-- Extending an active permutation by the identity imposes diagonal matching on every inactive copy. -/
theorem wickMatchingWeight_ofSubtype (a b : J → I) (S : Finset J) (π : Equiv.Perm S) :
    wickMatchingWeight a b (Equiv.Perm.ofSubtype π) =
      (∏ j ∈ Sᶜ, wickDelta (a j) (b j)) *
        wickMatchingWeight (fun j : S ↦ a j.val) (fun j : S ↦ b j.val) π := by
  classical
  unfold wickMatchingWeight
  rw [← Finset.prod_mul_prod_compl S, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem π (by simpa using hj)]
  · rw [← Finset.prod_coe_sort S (fun j ↦ wickDelta (a j) (b ((Equiv.Perm.ofSubtype π) j)))]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Equiv.Perm.ofSubtype_apply_coe]

omit [Fintype J] [DecidableEq J] in
private theorem wickPartial_integrable (a b : J → I) (S : Finset J) :
    Integrable (fun x ↦ ∏ j ∈ S, coordinate (a j) x * conj (coordinate (b j) x)) (law I) := by
  refine (wickCoordinate_permutation_integrable (fun j : S ↦ a j.val)
    (fun j : S ↦ b j.val)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.prod_coe_sort S (fun j ↦ coordinate (a j) x * conj (coordinate (b j) x))

/-- Contracting the retained Gaussian pairs and the covariance on their complement
is the Wick sum over permutations supported entirely on the retained labels. -/
private theorem wickPartial_moment (a b : J → I) (S : Finset J) :
    (∏ j ∈ Sᶜ, wickDelta (a j) (b j)) *
        (∫ x, ∏ j ∈ S, coordinate (a j) x * conj (coordinate (b j) x) ∂law I) =
      ∑ π ∈ Finset.univ with π.support ⊆ S, wickMatchingWeight a b π := by
  classical
  have hp (x : Sample I) : (∏ j ∈ S, coordinate (a j) x * conj (coordinate (b j) x)) =
      ∏ j : S, coordinate (a j.val) x * conj (coordinate (b j.val) x) :=
    (Finset.prod_coe_sort S _).symm
  simp_rw [hp]
  have hm : (∫ x, ∏ j : S, coordinate (a j.val) x * conj (coordinate (b j.val) x) ∂law I) =
      ∑ π : Equiv.Perm S, wickMatchingWeight (fun j : S ↦ a j.val) (fun j : S ↦ b j.val) π := by
    simp_rw [wickMatchingWeight_eq_ite]
    exact wickCoordinate_permutation_moment (fun j : S ↦ a j.val) (fun j : S ↦ b j.val)
  rw [hm]
  rw [Finset.mul_sum]
  simp_rw [← wickMatchingWeight_ofSubtype a b S]
  calc
    _ = ∑ π : {π : Equiv.Perm J // π.support ⊆ S}, wickMatchingWeight a b π.val :=
      (wickPermSupportedEquiv S).sum_comp fun π ↦ wickMatchingWeight a b π.val
    _ = _ := (Finset.sum_subtype (Finset.univ.filter (fun π : Equiv.Perm J ↦ π.support ⊆ S))
      (fun _ ↦ by simp) (wickMatchingWeight a b)).symm

omit [Fintype I] [DecidableEq I] in
private theorem wickAlternatingSupport (π : Equiv.Perm J) :
    (∑ T ∈ (Finset.univ : Finset J).powerset, if π.support ⊆ Tᶜ then (-1 : ℂ) ^ T.card else 0) =
      if π.support = Finset.univ then 1 else 0 := by
  have hfilter : (Finset.univ : Finset J).powerset.filter (fun T ↦ π.support ⊆ Tᶜ) =
      (π.supportᶜ).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact Finset.subset_compl_comm
  rw [← Finset.sum_filter, hfilter]
  simpa [apply_ite, Finset.compl_eq_empty_iff] using
    congrArg (fun n : ℤ ↦ (n : ℂ)) (Finset.sum_powerset_neg_one_pow_card (x := π.supportᶜ))

/-- The Gaussian pair centered by its actual trace-one coordinate covariance. -/
noncomputable def wickCenteredPair (a b : I) (x : Sample I) : ℂ :=
  coordinate a x * conj (coordinate b x) - wickDelta a b

private noncomputable def wickCenteringTerm (a b : J → I) (T : Finset J) (x : Sample I) : ℂ :=
  (-1 : ℂ) ^ T.card * (∏ j ∈ Tᶜ, coordinate (a j) x * conj (coordinate (b j) x)) *
    ∏ j ∈ T, wickDelta (a j) (b j)

private theorem wickCenteredProduct_expand (a b : J → I) (x : Sample I) :
    (∏ j, wickCenteredPair (a j) (b j) x) =
      ∑ T ∈ (Finset.univ : Finset J).powerset, wickCenteringTerm a b T x := by
  simpa only [wickCenteredPair, wickCenteringTerm, Finset.compl_eq_univ_sdiff] using
    Finset.prod_sub (fun j ↦ coordinate (a j) x * conj (coordinate (b j) x))
      (fun j ↦ wickDelta (a j) (b j)) Finset.univ

private theorem wickCenteringTerm_integrable (a b : J → I) (T : Finset J) :
    Integrable (wickCenteringTerm a b T) (law I) :=
  ((wickPartial_integrable a b Tᶜ).const_mul ((-1 : ℂ) ^ T.card)).mul_const _

theorem wickCenteredProduct_integrable (a b : J → I) :
    Integrable (fun x ↦ ∏ j, wickCenteredPair (a j) (b j) x) (law I) := by
  simp_rw [wickCenteredProduct_expand a b]
  exact integrable_finsetSum _ fun T _ ↦ wickCenteringTerm_integrable a b T

private theorem wickCenteringTerm_moment (a b : J → I) (T : Finset J) :
    (∫ x, wickCenteringTerm a b T x ∂law I) =
      (-1 : ℂ) ^ T.card * ∑ π ∈ Finset.univ with π.support ⊆ Tᶜ, wickMatchingWeight a b π := by
  unfold wickCenteringTerm
  rw [integral_mul_const, integral_const_mul, ← wickPartial_moment a b Tᶜ, compl_compl]
  ring

/-- The centered complex Wick formula. Only permutations that move every active
replica label survive, in the same original coordinate Gaussian law. -/
theorem wickCenteredProduct_moment (a b : J → I) :
    (∫ x, ∏ j, wickCenteredPair (a j) (b j) x ∂law I) =
      ∑ π : Equiv.Perm J, if π.support = Finset.univ then wickMatchingWeight a b π else 0 := by
  simp_rw [wickCenteredProduct_expand a b]
  rw [integral_finsetSum _ (fun T _ ↦ wickCenteringTerm_integrable a b T)]
  simp_rw [wickCenteringTerm_moment]
  calc
    _ = ∑ π : Equiv.Perm J,
        (∑ T ∈ (Finset.univ : Finset J).powerset, if π.support ⊆ Tᶜ then (-1 : ℂ) ^ T.card else 0) *
          wickMatchingWeight a b π := by
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_comm
    _ = _ := by simp only [wickAlternatingSupport, ite_mul, one_mul, zero_mul]

end PEPSProofs.ReadoutBorn

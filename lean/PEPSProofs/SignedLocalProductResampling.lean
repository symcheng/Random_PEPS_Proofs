import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-! Uniform resampling identities for the random minors in
`thm:signedlocalproducts`. All expectations below are finite. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Function
open scoped BigOperators

/-- A uniform row can be resampled independently of all other rows. -/
theorem expect_update {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (i : ι) (f : (ι → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 w, f (update x i w) := by
  let swap : ((ι → X) × X) → ((ι → X) × X) := fun p ↦ (update p.1 i p.2, p.1 i)
  have hinv : Involutive swap := by
    rintro ⟨x,w⟩
    simp [swap, update_idem]
  have he := Fintype.expect_equiv hinv.toPerm (fun p ↦ f (update p.1 i p.2))
    (fun p ↦ f p.1) (fun _ ↦ rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he.symm

/-- Only the coordinates on which the two columns disagree contribute.
Reorienting each such bit leaves a uniform independent Boolean vector. -/
theorem expect_difference {t : ℕ} (y z : Fin t → Bool) (g : ℝ → ℝ) :
    (𝔼 x : Fin t → Bool, g ((∑ i, if x i = y i then (1 : ℝ) else -1) -
        ∑ i, if x i = z i then (1 : ℝ) else -1)) =
      𝔼 w : {i // y i ≠ z i} → Bool, g (2 * ∑ i, if w i then (1 : ℝ) else -1) := by
  let p (i : Fin t) := y i ≠ z i
  let inst : DecidablePred p := fun i ↦ inferInstanceAs (Decidable (y i ≠ z i))
  let flip (i : {j // p j}) : Equiv.Perm Bool :=
    if y i then Equiv.refl _ else Equiv.boolNot
  let e := (Equiv.piEquivPiSubtypeProd p (fun _ ↦ Bool)).trans
    (Equiv.prodCongr (Equiv.piCongrRight flip) (Equiv.refl _))
  let F (w : {i // p i} → Bool) := g (2 * ∑ i, if w i then (1 : ℝ) else -1)
  refine (Fintype.expect_equiv e _ (fun b ↦ F b.1) ?_).trans ?_
  · intro x
    change _ = g (2 * ∑ i : {j // p j}, if flip i (x i) then (1 : ℝ) else -1)
    congr 1
    rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype p,
      sum_eq_zero (s := (univ : Finset {j // ¬ p j})) (by
        intro i _
        have hi : y i = z i := not_ne_iff.mp i.property
        simp [hi]), add_zero, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : y i ≠ z i := i.property
    unfold flip
    cases hy : y i <;> cases hz : z i <;> cases hx : x i <;>
      (try exact (hi (hy.trans hz.symm)).elim) <;> norm_num
  · rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const]
    rfl

/-- Fixing all but one row leaves an additive shift of its score
difference. A uniform bound for all shifts therefore controls the minor. -/
theorem resample_difference_le {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] (i : ι) (f : X → Y → ℝ) (a b : ι → Y)
    (g : ℝ → ℝ) (U : ℝ)
    (h : ∀ c : ℝ, (𝔼 w, g (c + (f w (a i) - f w (b i)))) ≤ U) :
    (𝔼 x : ι → X, g ((∑ j, f (x j) (a j)) - ∑ j, f (x j) (b j))) ≤ U := by
  rw [expect_update i]
  refine expect_le univ_nonempty fun x _ ↦ ?_
  let c := ∑ j ∈ univ.erase i, (f (x j) (a j) - f (x j) (b j))
  refine le_trans (le_of_eq (expect_congr rfl ?_)) (h c)
  intro w _
  congr 1
  rw [← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ i), update_self]
  exact congrArg (· + (f w (a i) - f w (b i))) (sum_congr rfl fun j hj ↦ by
    rw [update_of_ne (mem_erase.mp hj).1])

/-- Distinct column positions remain independent, including samples
where the two sign vectors take the same value. -/
theorem resample_columns_le {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [Nonempty Y] {i j : ι} (hij : i ≠ j) (f : Y → Y → ℝ)
    (U : ℝ) (h : ∀ y, (𝔼 z, f y z) ≤ U) : (𝔼 y : ι → Y, f (y i) (y j)) ≤ U := by
  rw [expect_update j]
  refine expect_le univ_nonempty fun y _ ↦ ?_
  simp only [update_of_ne hij, update_self]
  exact h (y i)

end PEPSProofs.SignedLocalProduct

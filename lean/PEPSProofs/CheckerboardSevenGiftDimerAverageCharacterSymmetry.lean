import PEPSProofs.CheckerboardSevenGiftDimerRecurrence

/-! Reordering exponents in the exact dimer character recurrence.
The alternating sign permits using a common cache entry for all
orderings and makes states with repeated exponents vanish. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The recurrence evaluates alternating coefficients under every
permutation of the requested exponent vector. -/
theorem dimerCharacterRecurrence_comp_perm {D : ℕ} (α : Fin D → ℕ)
    (orders : List ℕ) (m : Fin D → ℕ) (e : Equiv.Perm (Fin D)) :
    dimerCharacterRecurrence α orders (m ∘ e) =
      (Equiv.Perm.sign e : ℤ) * dimerCharacterRecurrence α orders m := by
  classical
  induction orders generalizing m with
  | nil =>
    simp only [dimerCharacterRecurrence, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun π ↦ ?_
    have hInv (i : Fin D) : (e * π).symm i = π.symm (e.symm i) := rfl
    have hCond : α ∘ π.symm = m ∘ e ↔ α ∘ (e * π).symm = m := by
      constructor
      · intro h
        funext i
        have hi := congrFun h (e.symm i)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hInv] using hi
      · intro h
        funext i
        have hi := congrFun h (e i)
        simpa only [Function.comp_apply, Equiv.symm_apply_apply, hInv] using hi
    change (if α ∘ π.symm = m ∘ e then (Equiv.Perm.sign π : ℤ) else 0) =
      (Equiv.Perm.sign e : ℤ) *
        (if α ∘ (e * π).symm = m then (Equiv.Perm.sign (e * π) : ℤ) else 0)
    by_cases h : α ∘ π.symm = m ∘ e
    · rw [ite_eq_left h, ite_eq_left (hCond.mp h), map_mul, Units.val_mul, ← mul_assoc,
        ← Units.val_mul, Int.units_mul_self]
      simp
    · rw [ite_eq_right h, ite_eq_right (fun hr ↦ h (hCond.mpr hr)), mul_zero]
  | cons r rs ih =>
    simp only [dimerCharacterRecurrence, Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp only [Function.comp_apply]
    by_cases h : r ≤ m (e i)
    · rw [ite_eq_left h, ite_eq_left h]
      have hUpd : Function.update (m ∘ e) i (m (e i) - r) =
          (Function.update m (e i) (m (e i) - r)) ∘ e := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · have hne : e j ≠ e i := fun h ↦ hj (e.injective h)
          simp [Function.update_of_ne hj, Function.update_of_ne hne]
      rw [hUpd, ih]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Equal exponents force the alternating coefficient to vanish. -/
theorem dimerCharacterRecurrence_zero_of_repeat {D : ℕ} (α : Fin D → ℕ)
    (orders : List ℕ) {m : Fin D → ℕ} (i j : Fin D) (hij : i ≠ j) (hm : m i = m j) :
    dimerCharacterRecurrence α orders m = 0 := by
  let e := Equiv.swap i j
  have hE : m ∘ e = m := by
    funext t
    by_cases hi : t = i
    · subst t; simp [e, hm]
    · by_cases hj : t = j
      · subst t; simp [e, hm]
      · simp [e, Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := dimerCharacterRecurrence_comp_perm α orders m e
  rw [hE, show Equiv.Perm.sign e = -1 from Equiv.Perm.sign_swap hij] at h
  change _ = (-1 : ℤ) * _ at h
  omega

#print axioms dimerCharacterRecurrence_comp_perm
#print axioms dimerCharacterRecurrence_zero_of_repeat

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

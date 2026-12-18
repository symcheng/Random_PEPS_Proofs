import PEPSProofs.ReadoutWickCentered
import PEPSProofs.ReadoutWickSpin

/-! Counting the matching virtual labels across a replica bond. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {J : Type*} [Fintype J] [DecidableEq J]

private abbrev WickOrbits (π : Equiv.Perm J) :=
  (↥π.cycleFactorsFinset) ⊕ Function.fixedPoints π

private def wickOrbit (π : Equiv.Perm J) (j : J) : WickOrbits π :=
  if h : j ∈ π.support then
    Sum.inl ⟨π.cycleOf j, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else Sum.inr ⟨j, Equiv.Perm.notMem_support.mp h⟩

private theorem wickOrbit_apply (π : Equiv.Perm J) (j : J) : wickOrbit π (π j) = wickOrbit π j := by
  by_cases h : j ∈ π.support
  · have hp : π j ∈ π.support := Equiv.Perm.apply_mem_support.mpr h
    simp [wickOrbit, h, hp]
  · rw [Equiv.Perm.notMem_support.mp h]

private theorem wickOrbit_surjective (π : Equiv.Perm J) : Function.Surjective (wickOrbit π) := by
  intro q
  cases q with
  | inl c =>
    have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1
    obtain ⟨j, hj⟩ := hcycle.nonempty_support
    have he : c.val = π.cycleOf j := Equiv.Perm.cycle_is_cycleOf hj c.property
    have hmem : j ∈ π.support := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (he ▸ c.property)
    refine ⟨j, ?_⟩
    simp only [wickOrbit, dite_eq_left hmem, Sum.inl.injEq]
    exact Subtype.ext he.symm
  | inr j =>
    refine ⟨j.val, ?_⟩
    have hj : j.val ∉ π.support := Equiv.Perm.notMem_support.mpr j.property
    simp [wickOrbit, hj]

private theorem wickOrbit_value_eq {D : ℕ} (π : Equiv.Perm J) (f : J → Fin D)
    (hf : ∀ j, f (π j) = f j) {a b : J} (hab : wickOrbit π a = wickOrbit π b) : f a = f b := by
  by_cases ha : a ∈ π.support <;> by_cases hb : b ∈ π.support
  · have hcyc : π.cycleOf a = π.cycleOf b := by simpa [wickOrbit, ha, hb] using hab
    obtain ⟨n, hn⟩ := ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support ha hb).mpr hcyc).exists_nat_pow_eq
    have hpow (k : ℕ) : f ((π ^ k) a) = f a := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
    rw [← hn, hpow]
  · simp [wickOrbit, ha, hb] at hab
  · simp [wickOrbit, ha, hb] at hab
  · simp only [wickOrbit, dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq] at hab
    exact congrArg (fun j : Function.fixedPoints π ↦ f j.val) hab

private noncomputable def wickInvariantEquiv (π : Equiv.Perm J) (D : ℕ) :
    {f : J → Fin D // ∀ j, f (π j) = f j} ≃ (WickOrbits π → Fin D) where
  toFun f q := f.val (Function.surjInv (wickOrbit_surjective π) q)
  invFun f := ⟨f ∘ wickOrbit π, fun j ↦ congrArg f (wickOrbit_apply π j)⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    exact wickOrbit_value_eq π f.val f.property (Function.rightInverse_surjInv (wickOrbit_surjective π) _)
  right_inv f := by
    funext q
    exact congrArg f (Function.rightInverse_surjInv (wickOrbit_surjective π) q)

/-- A virtual label may be chosen once per cycle, including the singleton fixed points. -/
theorem wickInvariantFunction_card (π : Equiv.Perm J) (D : ℕ) :
    Fintype.card {f : J → Fin D // ∀ j, f (π j) = f j} =
      D ^ (π.cycleType.card + (Fintype.card J - π.support.card)) := by
  rw [Fintype.card_congr (wickInvariantEquiv π D), Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, Fintype.card_coe, Equiv.Perm.cycleType_def,
    Multiset.card_map]
  rfl

omit [Fintype J] [DecidableEq J] in
private def wickMatchedBondEquiv (π τ : Equiv.Perm J) (D : ℕ) :
    {labels : (J → Fin D) × (J → Fin D) //
      (∀ j, labels.2 (π j) = labels.1 j) ∧ (∀ j, labels.2 (τ j) = labels.1 j)} ≃
      {x : J → Fin D // ∀ j, x ((π⁻¹ * τ) j) = x j} where
  toFun f := ⟨f.val.1, fun j ↦ by
    have hπ := f.property.1 ((π⁻¹ * τ) j)
    change f.val.2 (π (π.symm (τ j))) = f.val.1 (π.symm (τ j)) at hπ
    rw [π.apply_symm_apply] at hπ
    exact hπ.symm.trans (f.property.2 j)⟩
  invFun x := ⟨(x.val, x.val ∘ π.symm),
    ⟨fun j ↦ congrArg x.val (π.symm_apply_apply j), x.property⟩⟩
  left_inv f := Subtype.ext (Prod.ext rfl (funext fun j ↦ by
    have h := f.property.1 (π.symm j)
    rw [π.apply_symm_apply] at h
    exact h.symm))
  right_inv _ := rfl

/-- The partition function on a virtual bond with endpoint permutations `π` and `τ`. -/
def wickBondWeightSum (D : ℕ) (π τ : Equiv.Perm J) : ℂ :=
  ∑ x : J → Fin D, ∑ y : J → Fin D, wickMatchingWeight x y π * wickMatchingWeight x y τ

/-- The matching virtual-label pairs are counted by the cycles of the relative permutation. -/
theorem wickBondWeightSum_eq_cycle_power (D : ℕ) (π τ : Equiv.Perm J) :
    wickBondWeightSum D π τ = (D : ℂ) ^
      ((π⁻¹ * τ).cycleType.card + (Fintype.card J - (π⁻¹ * τ).support.card)) := by
  classical
  let p := fun labels : (J → Fin D) × (J → Fin D) ↦
    (∀ j, labels.2 (π j) = labels.1 j) ∧ (∀ j, labels.2 (τ j) = labels.1 j)
  unfold wickBondWeightSum
  rw [← Fintype.sum_prod_type (fun labels : (J → Fin D) × (J → Fin D) ↦
    wickMatchingWeight labels.1 labels.2 π * wickMatchingWeight labels.1 labels.2 τ)]
  calc
    _ = ∑ labels, if p labels then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun labels _ ↦ ?_
      rw [wickMatchingWeight_eq_ite, wickMatchingWeight_eq_ite]
      unfold p
      split_ifs <;> simp_all
    _ = (Fintype.card {labels // p labels} : ℂ) := by rw [Finset.sum_boole, Fintype.card_subtype]
    _ = _ := by rw [Fintype.card_congr (wickMatchedBondEquiv π τ D), wickInvariantFunction_card, Nat.cast_pow]

/-- The number of nontrivial cycles is at most half the number of moved labels. -/
theorem twice_wickCycleCount_le_support (π : Equiv.Perm J) : 2 * π.cycleType.card ≤ π.support.card := by
  have h := Multiset.card_nsmul_le_sum (s := π.cycleType) (a := 2)
    (fun _ hx ↦ Equiv.Perm.two_le_of_mem_cycleType hx)
  simp only [nsmul_eq_mul, Nat.cast_id, Equiv.Perm.sum_cycleType] at h
  omega

theorem wickSpinLength_add_orbitCount (π : Equiv.Perm J) :
    (π.cycleType.card + (Fintype.card J - π.support.card)) + wickSpinLength π = Fintype.card J := by
  have hs := Finset.card_le_univ π.support
  have hc := twice_wickCycleCount_le_support π
  unfold wickSpinLength
  omega

/-- Dividing by one factor of `D` per replica gives the Cayley-distance edge weight. -/
theorem wickBondWeightSum_eq_normalized_weight {D : ℕ} (hD : 0 < D) (π τ : Equiv.Perm J) :
    wickBondWeightSum D π τ / (D : ℂ) ^ Fintype.card J = (wickSpinEdgeWeight D π τ : ℂ) := by
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [wickBondWeightSum_eq_cycle_power]
  let k := (π⁻¹ * τ).cycleType.card + (Fintype.card J - (π⁻¹ * τ).support.card)
  let l := wickSpinDistance π τ
  have hk : k + l = Fintype.card J := wickSpinLength_add_orbitCount (π⁻¹ * τ)
  change (D : ℂ) ^ k / (D : ℂ) ^ Fintype.card J = _
  calc
    _ = (D : ℂ) ^ k / (D : ℂ) ^ (k + l) := by rw [hk]
    _ = ((D : ℂ) ^ l)⁻¹ := by
      rw [pow_add]
      field_simp [hne]
      simp only [k, pow_add]
    _ = _ := by simp [wickSpinEdgeWeight, l, inv_pow]

/-- The four-copy bond normalization used by the 21-state sum. -/
theorem wickBondWeightSum_eq_spin_weight {D : ℕ} (hD : 0 < D) (π τ : WickSpin) :
    wickBondWeightSum D π τ / (D : ℂ) ^ 4 = (wickSpinEdgeWeight D π τ : ℂ) := by
  simpa only [Fintype.card_fin] using wickBondWeightSum_eq_normalized_weight hD π τ

end PEPSProofs.ReadoutBorn

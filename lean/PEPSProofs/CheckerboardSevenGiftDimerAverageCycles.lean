import PEPSProofs.CheckerboardSevenGiftDimerCycles
import Mathlib.GroupTheory.Perm.Fin

/-! Every positive list of cycle lengths has an actual copy
permutation with exactly those cycles, including its fixed points. -/

open scoped BigOperators
noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private abbrev CycleSlots (orders : List ℕ) := Σ i : Fin orders.length, Fin (orders.get i)

private theorem card_cycleSlots (orders : List ℕ) : Fintype.card (CycleSlots orders) = orders.sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn, List.ofFn_get]

private def cycleSlotEquiv (orders : List ℕ) : CycleSlots orders ≃ Fin orders.sum :=
  (Fintype.equivFin _).trans (finCongr (card_cycleSlots orders))

private def cycleSlotRotation (orders : List ℕ) : Equiv.Perm (CycleSlots orders) :=
  Equiv.sigmaCongrRight (fun i ↦ finRotate (orders.get i))

/-- A copy permutation built by rotating separately the labeled blocks
whose cardinalities appear in the list. -/
def dimerOrderedCyclePermutation (orders : List ℕ) : Equiv.Perm (Fin orders.sum) :=
  (cycleSlotEquiv orders).permCongr (cycleSlotRotation orders)

private theorem cycleSlotRotation_pow (orders : List ℕ) (n : ℕ) (i : Fin orders.length)
    (j : Fin (orders.get i)) :
    (cycleSlotRotation orders ^ n) ⟨i, j⟩ = ⟨i, (finRotate (orders.get i) ^ n) j⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cycleSlotRotation, Equiv.sigmaCongrRight_apply,
      pow_succ', Equiv.Perm.mul_apply]

private theorem dimerOrderedCyclePermutation_pow (orders : List ℕ) (n : ℕ) (x : CycleSlots orders) :
    (dimerOrderedCyclePermutation orders ^ n) (cycleSlotEquiv orders x) =
      cycleSlotEquiv orders ((cycleSlotRotation orders ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, dimerOrderedCyclePermutation, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, pow_succ', Equiv.Perm.mul_apply]

private theorem finRotate_sameCycle_of_pos {n : ℕ} (hn : 0 < n) (x y : Fin n) :
    (finRotate n).SameCycle x y := by
  by_cases h : 2 ≤ n
  · apply (isCycle_finRotate_of_le h).sameCycle
    · rw [← Equiv.Perm.mem_support, support_finRotate_of_le h]
      exact Finset.mem_univ _
    · rw [← Equiv.Perm.mem_support, support_finRotate_of_le h]
      exact Finset.mem_univ _
  · have hn' : n = 1 := by omega
    subst n
    rw [Subsingleton.elim y x]

private theorem dimerOrderedCycle_sameCycle_iff (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r)
    (x y : CycleSlots orders) :
    (dimerOrderedCyclePermutation orders).SameCycle (cycleSlotEquiv orders x) (cycleSlotEquiv orders y) ↔
      x.1 = y.1 := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · intro h
    obtain ⟨n, _, _, hn⟩ := h.exists_pow_eq _
    rw [dimerOrderedCyclePermutation_pow, cycleSlotRotation_pow] at hn
    have hSame : (⟨i, (finRotate (orders.get i) ^ n) x⟩ : CycleSlots orders) = ⟨j, y⟩ :=
      (cycleSlotEquiv orders).injective hn
    change i = j
    exact congrArg (fun z : CycleSlots orders ↦ z.1) hSame
  · intro hij
    change i = j at hij
    subst j
    have hi := hPos (orders.get i) (List.get_mem _ _)
    obtain ⟨n, _, _, hn⟩ := (finRotate_sameCycle_of_pos hi x y).exists_pow_eq _
    have hPow := dimerOrderedCyclePermutation_pow orders n ⟨i, x⟩
    rw [cycleSlotRotation_pow, hn] at hPow
    rw [← hPow]
    exact (Equiv.Perm.sameCycle_pow_right (n := n)).mpr (Equiv.Perm.SameCycle.refl _ _)

private theorem cycleOf_eq_iff_slot_eq (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r)
    (x y : Fin orders.sum) :
    replicaCycleOf (dimerOrderedCyclePermutation orders) x =
      replicaCycleOf (dimerOrderedCyclePermutation orders) y ↔
        ((cycleSlotEquiv orders).symm x).1 = ((cycleSlotEquiv orders).symm y).1 := by
  have h := dimerOrderedCycle_sameCycle_iff orders hPos
    ((cycleSlotEquiv orders).symm x) ((cycleSlotEquiv orders).symm y)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h]
  exact Quotient.eq

private def orderedCycleLabelEquiv (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r) :
    ReplicaCycles (dimerOrderedCyclePermutation orders) ≃ Fin orders.length := by
  let L : ReplicaCycles (dimerOrderedCyclePermutation orders) → Fin orders.length :=
    Quotient.lift (fun x ↦ ((cycleSlotEquiv orders).symm x).1) (fun x y h ↦
      (cycleOf_eq_iff_slot_eq orders hPos x y).mp (Quotient.sound h))
  refine Equiv.ofBijective L ⟨?_, ?_⟩
  · intro c d
    refine Quotient.inductionOn₂ c d fun x y h ↦ ?_
    exact (cycleOf_eq_iff_slot_eq orders hPos x y).mpr h
  · intro i
    have hi := hPos (orders.get i) (List.get_mem _ _)
    refine ⟨replicaCycleOf (dimerOrderedCyclePermutation orders) (cycleSlotEquiv orders ⟨i, ⟨0, hi⟩⟩), ?_⟩
    change ((cycleSlotEquiv orders).symm (cycleSlotEquiv orders ⟨i, ⟨0, hi⟩⟩)).1 = _
    rw [Equiv.symm_apply_apply]

private theorem orderedCycleLabelEquiv_mk (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r)
    (x : Fin orders.sum) :
    orderedCycleLabelEquiv orders hPos (replicaCycleOf (dimerOrderedCyclePermutation orders) x) =
      ((cycleSlotEquiv orders).symm x).1 := rfl

private def sigma_fst_fiber_equiv {I : Type*} {Y : I → Type*} (i : I) :
    {x : Sigma Y // x.fst = i} ≃ Y i where
  toFun x := x.property ▸ x.val.snd
  invFun y := ⟨⟨i, y⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j, x⟩, h⟩
    cases h
    rfl
  right_inv := fun _ ↦ rfl

private theorem orderedCycleLength_eq (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r)
    (c : ReplicaCycles (dimerOrderedCyclePermutation orders)) :
    replicaCycleLength c = orders.get (orderedCycleLabelEquiv orders hPos c) := by
  classical
  let e := cycleSlotEquiv orders
  let E := orderedCycleLabelEquiv orders hPos
  have h (x : Fin orders.sum) :
      replicaCycleOf (dimerOrderedCyclePermutation orders) x = c ↔ (e.symm x).1 = E c := by
    rw [← orderedCycleLabelEquiv_mk orders hPos x]
    exact E.injective.eq_iff.symm
  have hE :
      {x : Fin orders.sum // replicaCycleOf (dimerOrderedCyclePermutation orders) x = c} ≃
        {x : CycleSlots orders // x.1 = E c} := e.symm.subtypeEquiv h
  unfold replicaCycleLength
  rw [Fintype.card_congr (hE.trans (sigma_fst_fiber_equiv (E c))), Fintype.card_fin]

/-- The actual cycle multiset of the constructed copy permutation is
the input list, with multiplicities and fixed points preserved. -/
theorem orderedCyclePermutation_cycleLengths (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r) :
    (orders : Multiset ℕ) =
      (Finset.univ : Finset (ReplicaCycles (dimerOrderedCyclePermutation orders))).val.map replicaCycleLength := by
  let E := orderedCycleLabelEquiv orders hPos
  have hMap : (Finset.univ : Finset (Fin orders.length)).val =
      (Finset.univ : Finset (ReplicaCycles (dimerOrderedCyclePermutation orders))).val.map E := by
    have h := congrArg Finset.val (Finset.univ_map_equiv_to_embedding E).symm
    rw [Finset.map_val] at h
    exact h
  have hList : orders = (List.finRange orders.length).map orders.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hUniv : (↑(List.finRange orders.length) : Multiset (Fin orders.length)) =
      (Finset.univ : Finset (Fin orders.length)).val := by
    have hFin := congrArg Finset.val (List.toFinset_finRange orders.length)
    have hnd : (↑(List.finRange orders.length) : Multiset (Fin orders.length)).Nodup :=
      List.nodup_finRange _
    change (↑(List.finRange orders.length) : Multiset (Fin orders.length)).dedup = _ at hFin
    rwa [Multiset.dedup_eq_self.mpr hnd] at hFin
  calc
    (orders : Multiset ℕ) = ((List.finRange orders.length : Multiset (Fin orders.length)).map orders.get) :=
      congrArg (fun xs : List ℕ ↦ (xs : Multiset ℕ)) hList
    _ = _ := by
      rw [hUniv, hMap, Multiset.map_map]
      congr 1
      exact funext fun c ↦ (orderedCycleLength_eq orders hPos c).symm

/-- Products over the actual cycles of the constructed permutation
equal the products over the original list of lengths. -/
theorem orderedCyclePermutation_prod_cycles (orders : List ℕ) (hPos : ∀ r ∈ orders, 0 < r)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ c : ReplicaCycles (dimerOrderedCyclePermutation orders), f (replicaCycleLength c)) =
      (orders.map f).prod := by
  have h := congrArg (fun xs : Multiset ℕ ↦ (xs.map f).prod)
    (orderedCyclePermutation_cycleLengths orders hPos)
  rw [Multiset.map_map] at h
  exact h.symm

#print axioms orderedCyclePermutation_cycleLengths

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

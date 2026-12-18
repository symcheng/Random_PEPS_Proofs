import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterSymmetry
import PEPSProofs.CheckerboardSevenGiftDimerAverageGrouping

/-! Exact reusable character rows for the finite grouped dimer table.
A lookup is applied to the sorted exponents. If the lookup misses,
the original integer recurrence is used. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.EightDimerCertificate (partitions)

private def dimerCacheDelta (D : ℕ) := Partition.shiftedPart (0 : Fin D → ℕ)

private def dimerCachePart {D : ℕ} (xs : List ℕ) (i : Fin D) : ℕ := xs[i.val]?.getD 0

private def dimerCacheSortingPermutation {D : ℕ} (m : Fin D → ℕ) : Equiv.Perm (Fin D) :=
  (List.finRange D).foldl (fun p i ↦ (List.finRange D).foldl (fun q j ↦
    if i < j && m (q i) < m (q j) then q * Equiv.swap i j else q) p) 1

private def dimerCacheLookup {D : ℕ} (entries : List (List ℕ × ℤ)) (orders : List ℕ)
    (m : Fin D → ℕ) : ℤ :=
  match entries.find? (fun r ↦ r.1 == List.ofFn m) with
  | some r => r.2
  | none => dimerCharacterRecurrence (dimerCacheDelta D) orders m

private def dimerCacheLookupSorted {D : ℕ} (entries : List (List ℕ × ℤ)) (orders : List ℕ)
    (m : Fin D → ℕ) : ℤ :=
  if Function.Injective m then
    let q := dimerCacheSortingPermutation m
    (Equiv.Perm.sign q : ℤ) * dimerCacheLookup entries orders (m ∘ q)
  else 0

/-- The table of exact integer characters at all shifted partitions,
sharing the rows for the common remaining cycle list. -/
def dimerCharacterCacheRows (D : ℕ) : List ℕ → List (List ℕ × ℤ)
  | [] => [(List.ofFn (dimerCacheDelta D), 1)]
  | r :: rs =>
    let previous := dimerCharacterCacheRows D rs
    let k := r + rs.sum
    (partitions D k k).map fun xs ↦
      let m := Partition.shiftedPart (dimerCachePart xs : Fin D → ℕ)
      (List.ofFn m, ∑ i : Fin D, if r ≤ m i then
        dimerCacheLookupSorted previous rs (Function.update m i (m i - r)) else 0)

private theorem dimerCacheLookup_eq {D : ℕ} (entries : List (List ℕ × ℤ)) (orders : List ℕ)
    (h : ∀ r ∈ entries, ∀ m : Fin D → ℕ, r.1 = List.ofFn m →
      r.2 = dimerCharacterRecurrence (dimerCacheDelta D) orders m) (m : Fin D → ℕ) :
    dimerCacheLookup entries orders m = dimerCharacterRecurrence (dimerCacheDelta D) orders m := by
  unfold dimerCacheLookup
  split
  · rename_i row hrow
    have hKey : (row.1 == List.ofFn m) = true :=
      List.find?_some (p := fun r : List ℕ × ℤ ↦ r.1 == List.ofFn m) hrow
    exact h row (List.mem_of_find?_eq_some hrow) m (beq_iff_eq.mp hKey)
  · rfl

private theorem dimerCacheLookupSorted_eq {D : ℕ} (entries : List (List ℕ × ℤ)) (orders : List ℕ)
    (h : ∀ r ∈ entries, ∀ m : Fin D → ℕ, r.1 = List.ofFn m →
      r.2 = dimerCharacterRecurrence (dimerCacheDelta D) orders m) (m : Fin D → ℕ) :
    dimerCacheLookupSorted entries orders m = dimerCharacterRecurrence (dimerCacheDelta D) orders m := by
  unfold dimerCacheLookupSorted
  split
  · simp only [dimerCacheLookup_eq entries orders h, dimerCharacterRecurrence_comp_perm,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  · rename_i hn
    obtain ⟨i, j, hm, hne⟩ := Function.not_injective_iff.mp hn
    exact (dimerCharacterRecurrence_zero_of_repeat _ _ i j hne hm).symm

private theorem dimerCharacterRecurrence_delta_nil (D : ℕ) :
    dimerCharacterRecurrence (dimerCacheDelta D) [] (dimerCacheDelta D) = 1 := by
  classical
  unfold dimerCharacterRecurrence
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin D))]
  · have he : (1 : Equiv.Perm (Fin D)).symm = Equiv.refl _ := rfl
    simp [he]
  · intro π _ hπ
    have hn : dimerCacheDelta D ∘ π.symm ≠ dimerCacheDelta D := by
      intro h
      have hd : StrictAnti (dimerCacheDelta D) := Partition.strictAnti_shiftedPart (by
        intro i j _
        exact le_rfl)
      have hSymm : π.symm = Equiv.refl _ := by
        ext i
        exact congrArg Fin.val (hd.injective (congrFun h i))
      have hOne : π = 1 := by
        simpa only [Equiv.symm_symm, Equiv.refl_symm, Equiv.Perm.one_def] using (congrArg Equiv.symm hSymm)
      exact hπ hOne
    rw [ite_eq_right hn]
  · simp

private theorem dimerCharacterCacheRows_valid (D : ℕ) (orders : List ℕ) :
    ∀ row ∈ dimerCharacterCacheRows D orders, ∀ m : Fin D → ℕ, row.1 = List.ofFn m →
      row.2 = dimerCharacterRecurrence (dimerCacheDelta D) orders m := by
  induction orders with
  | nil =>
    intro row hrow m hm
    rw [dimerCharacterCacheRows] at hrow
    rcases List.mem_singleton.mp hrow with rfl
    have hm' := List.ofFn_injective hm
    subst m
    exact (dimerCharacterRecurrence_delta_nil D).symm
  | cons r rs ih =>
    intro row hrow m hm
    rw [dimerCharacterCacheRows] at hrow
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrow
    change List.ofFn (Partition.shiftedPart (dimerCachePart p : Fin D → ℕ)) = List.ofFn m at hm
    have hm' := List.ofFn_injective hm
    subst m
    simp only [dimerCacheLookupSorted_eq _ _ ih, dimerCharacterRecurrence]

private def dimerCachedTraceTerm {D : ℕ} (b : ℕ) (orders : List ℕ) (rows : List (List ℕ × ℤ))
    (p : Fin D → ℕ) : ℚ :=
  (dimerCacheLookup rows orders (Partition.shiftedPart p) : ℚ) *
    (∏ i : Fin D, (b - i.val).ascFactorial (p i) : ℕ) * dimerTraceVandermonde p /
      (∏ ij ∈ Partition.rowPairs D, (ij.2.val - ij.1.val) : ℕ)

/-- The exact rational normalized Wishart mixed moment computed using
the efficiently shared character recurrence. -/
def dimerCachedTraceTable (D b : ℕ) (orders : List ℕ) : ℚ :=
  let rows := dimerCharacterCacheRows D orders
  (((partitions D orders.sum orders.sum).map fun xs ↦
    dimerCachedTraceTerm b orders rows (dimerCachePart xs : Fin D → ℕ)).sum) /
    ((b * D).ascFactorial orders.sum : ℚ)

/-- The cached and uncached spectral evaluations agree exactly. -/
theorem dimerCachedTraceTable_eq (D b : ℕ) (orders : List ℕ) :
    dimerCachedTraceTable D b orders = dimerWishartTraceTable D b orders := by
  have hTerm (p : Fin D → ℕ) :
      dimerCachedTraceTerm b orders (dimerCharacterCacheRows D orders) p = dimerTraceTableTerm b orders p := by
    unfold dimerCachedTraceTerm
    rw [dimerCacheLookup_eq _ _ (dimerCharacterCacheRows_valid D orders)]
    rfl
  dsimp only [dimerCachedTraceTable, dimerWishartTraceTable]
  simp_rw [hTerm]
  rfl

/-- Optimized executable angle numerator for a grouped Bell table. -/
def dimerCachedGroupedBellTable (a D b K c k : ℕ) : ℚ :=
  let rows := dimerBellCycleRows a k
  let keys := (rows.map fun r ↦ dimerReducedCycleKey r.1).dedup
  (keys.map fun key ↦ ((rows.map fun r ↦ if dimerReducedCycleKey r.1 = key then r.2 else 0).sum) *
    (dimerCachedTraceTable D b key * dimerCachedTraceTable K c key)).sum

theorem dimerCachedGroupedBellTable_eq (a D b K c k : ℕ) :
    dimerCachedGroupedBellTable a D b K c k = dimerGroupedBellTable a D b K c k := by
  unfold dimerCachedGroupedBellTable dimerGroupedBellTable
  simp only [dimerCachedTraceTable_eq]
  rfl

#print axioms dimerCachedTraceTable_eq
#print axioms dimerCachedGroupedBellTable_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

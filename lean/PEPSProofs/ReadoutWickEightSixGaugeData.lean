import PEPSProofs.ReadoutWickEightSixOrbitCertificate

/-! Reassemble the actual gauge from its 148 checked disjoint orbits. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 4096

abbrev WickEightSixOrbitIndex := Fin wickEightSixData.size

theorem wickEightSixRepresentative_mem (i : WickEightSixOrbitIndex) :
    wickEightSixRepresentative i ∈ wickEightSpinStates :=
  (wickEightSixOrbitCheck_sound i (wickEightSixAllOrbitChecks i)).1

theorem wickEightSixRepresentativeOrbitKey (i : WickEightSixOrbitIndex) :
    wickEightOrbitKey (wickEightSixRepresentative i) = some (wickEightPermCode (wickEightSixRepresentative i)) :=
  (wickEightSixOrbitCheck_sound i (wickEightSixAllOrbitChecks i)).2.2.1

theorem wickEightSixOrbitSize_eq (i : WickEightSixOrbitIndex) :
    (wickEightOrbit (wickEightSixRepresentative i)).card = wickEightSixOrbitSize i :=
  (wickEightSixOrbitCheck_sound i (wickEightSixAllOrbitChecks i)).2.2.2

private theorem wickEightSixRepresentativeKeys_injective :
    Function.Injective (fun i ↦ wickEightOrbitKey (wickEightSixRepresentative i)) := by
  intro i j h
  change wickEightOrbitKey (wickEightSixRepresentative i) = wickEightOrbitKey (wickEightSixRepresentative j) at h
  rw [wickEightSixRepresentativeOrbitKey i, wickEightSixRepresentativeOrbitKey j] at h
  exact wickEightSixRepresentativeCodes_injective (Option.some.inj h)

theorem wickEightSixOrbits_pairwiseDisjoint :
    (↑(Finset.univ : Finset WickEightSixOrbitIndex) : Set WickEightSixOrbitIndex).PairwiseDisjoint
      (fun i ↦ wickEightOrbit (wickEightSixRepresentative i)) := by
  intro i _ j _ hij
  exact wickEightOrbit_disjoint_of_key_ne (fun hk ↦ hij (wickEightSixRepresentativeKeys_injective hk))

/-- The representative orbits form a partition of all 37,577 states. -/
theorem wickEightSixOrbits_union : (Finset.univ : Finset WickEightSixOrbitIndex).biUnion
    (fun i ↦ wickEightOrbit (wickEightSixRepresentative i)) = wickEightSpinStates := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact wickEightOrbit_subset_states (wickEightSixRepresentative_mem i) hi
  · rw [Finset.card_biUnion wickEightSixOrbits_pairwiseDisjoint, wickEightSpinStates_card]
    simp only [wickEightSixOrbitSize_eq, wickEightSixOrbitSize_sum, le_refl]

theorem wickEightSixOrbits_cover {s : WickEightSpin} (hs : s ∈ wickEightSpinStates) :
    ∃ i : WickEightSixOrbitIndex, s ∈ wickEightOrbit (wickEightSixRepresentative i) := by
  rw [← wickEightSixOrbits_union] at hs
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
  exact ⟨i, hi⟩

/-- Gauge numerator of an allowed spin, with positive extension outside the support states. -/
def wickEightSixWeight (s : WickEightSpin) : ℕ :=
  max 1 (Finset.univ.sup fun i : WickEightSixOrbitIndex ↦
    if wickEightOrbitKey s = wickEightOrbitKey (wickEightSixRepresentative i) then wickEightSixNumerator i else 1)

theorem wickEightSixWeight_eq_of_orbit {i : WickEightSixOrbitIndex} {s : WickEightSpin}
    (hs : s ∈ wickEightOrbit (wickEightSixRepresentative i)) : wickEightSixWeight s = wickEightSixNumerator i := by
  have hk := wickEightOrbitKey_eq_of_mem hs
  have hw := (wickEightSixOrbitCheck_sound i (wickEightSixAllOrbitChecks i)).2.1.1
  unfold wickEightSixWeight
  rw [hk]
  apply le_antisymm
  · apply max_le (by omega)
    refine Finset.sup_le fun j _ ↦ ?_
    split_ifs with hj
    · rw [wickEightSixRepresentativeKeys_injective hj]
    · omega
  · have h := Finset.le_sup (s := Finset.univ) (f := fun j : WickEightSixOrbitIndex ↦
      if wickEightOrbitKey (wickEightSixRepresentative i) = wickEightOrbitKey (wickEightSixRepresentative j)
        then wickEightSixNumerator j else 1) (Finset.mem_univ i)
    simp only [ite_true] at h
    exact h.trans (le_max_right _ _)

theorem wickEightSixWeight_conj (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    (s : WickEightSpin) : wickEightSixWeight (MulAut.conj (wickEightPairRelabel p u) s) = wickEightSixWeight s := by
  unfold wickEightSixWeight
  rw [wickEightOrbitKey_eq_of_mem (mem_wickEightOrbit_iff.mpr ⟨p, u, rfl⟩)]

theorem wickEightSixWeight_pos (s : WickEightSpin) : 0 < wickEightSixWeight s :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The normalization inequalities needed by the boundary and seam bounds. -/
theorem wickEightSixWeight_bounds {s : WickEightSpin} (hs : s ∈ wickEightSpinStates) :
    68980 ≤ wickEightSixWeight s ∧ wickEightSixWeight s ≤ 10000000 ∧
      10000000 ≤ wickEightSixWeight s * 6 ^ (wickSpinLength s - 2) := by
  obtain ⟨i, hi⟩ := wickEightSixOrbits_cover hs
  rw [wickEightSixWeight_eq_of_orbit hi]
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp hi
  rw [wickSpinLength_conj]
  exact (wickEightSixOrbitCheck_sound i (wickEightSixAllOrbitChecks i)).2.1

/-- Group one integer row by the target orbits, so its gauge powers are
evaluated once per orbit. -/
def wickEightSixOrbitRow (k : ℕ) (s : WickEightSpin) : ℕ :=
  ∑ i : WickEightSixOrbitIndex, 2 ^ (7 - wickSpinLength (wickEightSixRepresentative i)) *
    wickEightSixNumerator i ^ (4 - k) *
      ∑ t ∈ wickEightOrbit (wickEightSixRepresentative i), 6 ^ (k * (7 - wickSpinDistance s t))

theorem wickEightSixOrbitRow_eq (k : ℕ) (s : WickEightSpin) :
    wickEightSixOrbitRow k s = wickEightSixRowNumerator wickEightSixWeight k s := by
  unfold wickEightSixOrbitRow wickEightSixRowNumerator
  rw [← wickEightSixOrbits_union, Finset.sum_biUnion wickEightSixOrbits_pairwiseDisjoint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [wickEightSixWeight_eq_of_orbit ht]
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp ht
  rw [wickSpinLength_conj]

end PEPSProofs.ReadoutBorn

import PEPSProofs.ReadoutWickEightEnumeration
import PEPSProofs.ReadoutWickEightCount
import Mathlib.Data.Nat.Digits.Defs

/-! Construct the orbits in the order used by the integer gauge certificate. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- The big-endian base-eight code of a permutation in the certificate. -/
def wickEightPermCode (s : WickEightSpin) : ℕ :=
  Nat.ofDigits 8 (List.ofFn fun i : Fin 8 ↦ (s i.rev).val)

theorem wickEightPermCode_injective : Function.Injective wickEightPermCode := by
  intro s t h
  have hdigit (σ : WickEightSpin) : ∀ x ∈ List.ofFn (fun i : Fin 8 ↦ (σ i.rev).val), x < 8 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact (σ j.rev).isLt
  have hword := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 8)
    (List.length_ofFn.trans List.length_ofFn.symm) (hdigit s) (hdigit t) h
  have hs : (fun i : Fin 8 ↦ (s i.rev).val) = fun i ↦ (t i.rev).val := List.ofFn_injective hword
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa only [Fin.rev_rev] using congrFun hs i.rev

/-- The low four bits specify the swaps inside the four replica pairs. -/
def wickEightWithin (bits : Fin 16) (p : Fin 4) : Equiv.Perm (Fin 2) :=
  if bits.val.testBit p.val then Equiv.swap 0 1 else 1

private theorem wickEightWithin_surjective : Function.Surjective wickEightWithin := by
  decide +kernel

/-- Enumerate the orbit under the 24 pair permutations and 16 choices of within-pair swaps. -/
def wickEightOrbitList (s : WickEightSpin) : List WickEightSpin :=
  (wickPermutationList 4).flatMap fun p ↦ (List.finRange 16).map fun bits ↦
    MulAut.conj (wickEightPairRelabel p (wickEightWithin bits)) s

/-- The orbit is a set even when some of the 384 relabelings produce the same spin. -/
def wickEightOrbit (s : WickEightSpin) : Finset WickEightSpin := (wickEightOrbitList s).toFinset

theorem mem_wickEightOrbit_iff {s t : WickEightSpin} : t ∈ wickEightOrbit s ↔
    ∃ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2)),
      t = MulAut.conj (wickEightPairRelabel p u) s := by
  simp only [wickEightOrbit, List.mem_toFinset, wickEightOrbitList, List.mem_flatMap, List.mem_map,
    mem_wickPermutationList, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, bits, h⟩
    exact ⟨p, wickEightWithin bits, h.symm⟩
  · rintro ⟨p, u, rfl⟩
    obtain ⟨bits, rfl⟩ := wickEightWithin_surjective u
    exact ⟨p, bits, rfl⟩

theorem wickEightOrbit_self (s : WickEightSpin) : s ∈ wickEightOrbit s :=
  mem_wickEightOrbit_iff.mpr ⟨1, fun _ ↦ 1, by simp [wickEightPairRelabel_one]⟩

theorem wickEightOrbit_subset_states {s : WickEightSpin} (hs : s ∈ wickEightSpinStates) :
    wickEightOrbit s ⊆ wickEightSpinStates := by
  rintro t ht
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp ht
  exact (wickEightSpinStates_conj_iff p u s).mpr hs

private theorem wickEightOrbit_subset_of_mem {s t : WickEightSpin} (ht : t ∈ wickEightOrbit s) :
    wickEightOrbit t ⊆ wickEightOrbit s := by
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp ht
  rintro z hz
  obtain ⟨q, v, rfl⟩ := mem_wickEightOrbit_iff.mp hz
  refine mem_wickEightOrbit_iff.mpr ⟨q * p, fun i ↦ v (p i) * u i, ?_⟩
  rw [← wickEightPairRelabel_mul, map_mul]
  rfl

theorem wickEightOrbit_eq_of_mem {s t : WickEightSpin} (ht : t ∈ wickEightOrbit s) :
    wickEightOrbit t = wickEightOrbit s := by
  refine Finset.Subset.antisymm (wickEightOrbit_subset_of_mem ht) (wickEightOrbit_subset_of_mem ?_)
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp ht
  refine mem_wickEightOrbit_iff.mpr ⟨p.symm, fun j ↦ (u (p.symm j)).symm, ?_⟩
  simp only [wickEightPairRelabel_inv, map_inv]
  exact ((MulAut.conj (wickEightPairRelabel p u)).symm_apply_apply s).symm

/-- The integer codes can be sorted, compared and deduplicated without equality
tests on proof-carrying permutations. -/
def wickEightOrbitCodes (s : WickEightSpin) : List ℕ := (wickEightOrbitList s).map wickEightPermCode

theorem mem_wickEightOrbitCodes {s : WickEightSpin} {n : ℕ} : n ∈ wickEightOrbitCodes s ↔
    ∃ t ∈ wickEightOrbit s, wickEightPermCode t = n := by
  simp [wickEightOrbitCodes, wickEightOrbit]

/-- The least code identifies an orbit independently of its starting spin. -/
def wickEightOrbitKey (s : WickEightSpin) : Option ℕ := (wickEightOrbitCodes s).min?

theorem wickEightOrbitKey_eq_of_mem {s t : WickEightSpin} (ht : t ∈ wickEightOrbit s) :
    wickEightOrbitKey t = wickEightOrbitKey s := by
  have hs : wickEightPermCode s ∈ wickEightOrbitCodes s :=
    mem_wickEightOrbitCodes.mpr ⟨s, wickEightOrbit_self s, rfl⟩
  obtain ⟨n, hmin⟩ := Option.ne_none_iff_exists'.mp
    (show wickEightOrbitKey s ≠ none by
      intro hnone
      exact List.ne_nil_of_mem hs (List.min?_eq_none_iff.mp hnone))
  rw [hmin]
  exact List.min?_eq_some_iff.mpr (by
    simpa only [mem_wickEightOrbitCodes, wickEightOrbit_eq_of_mem ht] using List.min?_eq_some_iff.mp hmin)

theorem wickEightOrbit_disjoint_of_key_ne {s t : WickEightSpin} (h : wickEightOrbitKey s ≠ wickEightOrbitKey t) :
    Disjoint (wickEightOrbit s) (wickEightOrbit t) := by
  refine Finset.disjoint_left.mpr fun z hzs hzt ↦ h ?_
  rw [← wickEightOrbitKey_eq_of_mem hzs, wickEightOrbitKey_eq_of_mem hzt]

theorem wickEightOrbit_card_eq_codes (s : WickEightSpin) :
    (wickEightOrbit s).card = (wickEightOrbitCodes s).toFinset.card := by
  have he : (wickEightOrbitCodes s).toFinset = (wickEightOrbit s).image wickEightPermCode := by
    ext n
    simp only [List.mem_toFinset, Finset.mem_image, mem_wickEightOrbitCodes]
  rw [he, Finset.card_image_of_injective _ wickEightPermCode_injective]

end PEPSProofs.ReadoutBorn

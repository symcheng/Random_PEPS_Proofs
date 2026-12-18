import PEPSProofs.ReadoutWickEightIntegerRows
import PEPSProofs.ReadoutWickEightLength
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Permutation

/-! Enumerate the exact finite domain of the integer-row computation. -/

open scoped BigOperators List

namespace PEPSProofs.ReadoutBorn

/-- A permutation word lists each element of `Fin n` exactly once. -/
abbrev WickPermWord (n : ℕ) := {l : List (Fin n) // l ~ List.finRange n}

/-- Read a permutation and its inverse from a word, by `get` and `idxOf`. -/
def wickPermOfWord {n : ℕ} (w : WickPermWord n) : Equiv.Perm (Fin n) :=
  (finCongr (by simpa using w.property.length_eq.symm)).trans
    (List.Nodup.getEquivOfForallMemList w.val (w.property.nodup_iff.mpr (List.nodup_finRange n))
      (fun i ↦ w.property.mem_iff.mpr (List.mem_finRange i)))

def wickPermToWord {n : ℕ} (s : Equiv.Perm (Fin n)) : WickPermWord n := by
  refine ⟨List.ofFn s, List.perm_of_nodup_nodup_toFinset_eq
    (List.nodup_ofFn_ofInjective s.injective) (List.nodup_finRange n) ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := s.surjective i
  simp only [List.mem_toFinset, List.mem_finRange, iff_true]
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

theorem wickPermOfWord_toWord {n : ℕ} (s : Equiv.Perm (Fin n)) : wickPermOfWord (wickPermToWord s) = s := by
  apply Equiv.ext
  intro i
  change (List.ofFn s).get (finCongr _ i) = s i
  rw [List.get_ofFn]
  rfl

theorem wickPermToWord_ofWord {n : ℕ} (w : WickPermWord n) : wickPermToWord (wickPermOfWord w) = w := by
  apply Subtype.ext
  change List.ofFn (wickPermOfWord w) = w.val
  apply List.ext_get
  · exact List.length_ofFn.trans (by simpa using w.property.length_eq.symm)
  · intro i hi hw
    rw [List.get_ofFn]
    rfl

/-- List the permutations using the structurally recursive insertion algorithm. -/
def wickPermutationList (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  ((List.finRange n).permutations').pmap (fun l h ↦ wickPermOfWord ⟨l, h⟩)
    (fun _ h ↦ List.mem_permutations'.mp h)

theorem wickPermutationList_nodup (n : ℕ) : (wickPermutationList n).Nodup := by
  unfold wickPermutationList
  have hn := (List.permutations_perm_permutations' (List.finRange n)).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange n))
  refine hn.pmap ?_
  intro a ha b hb he
  exact congrArg Subtype.val ((wickPermToWord_ofWord ⟨a, ha⟩).symm.trans
    ((congrArg wickPermToWord he).trans (wickPermToWord_ofWord ⟨b, hb⟩)))

theorem mem_wickPermutationList {n : ℕ} (s : Equiv.Perm (Fin n)) : s ∈ wickPermutationList n := by
  unfold wickPermutationList
  refine List.mem_pmap.mpr ⟨(wickPermToWord s).val, List.mem_permutations'.mpr (wickPermToWord s).property, ?_⟩
  exact wickPermOfWord_toWord s

/-- The finite ordered list used by the row checker. -/
def wickEightSpinList : List WickEightSpin :=
  (wickPermutationList 8).filter fun s ↦ decide (∀ p : Fin 4,
    s (wickEightReplicaIndex p 0) ≠ wickEightReplicaIndex p 0 ∨
      s (wickEightReplicaIndex p 1) ≠ wickEightReplicaIndex p 1)

theorem wickEightSpinList_nodup : wickEightSpinList.Nodup := (wickPermutationList_nodup 8).filter _

/-- The executable list uses precisely the states of the four-pair Wick sum. -/
theorem wickEightSpinList_toFinset : wickEightSpinList.toFinset = wickEightSpinStates := by
  ext s
  simp [wickEightSpinList, wickEightSpinStates, Equiv.Perm.mem_support, mem_wickPermutationList]

/-- Integer row evaluation on the permutation list, using the executable
eight-label length on each spin and relative permutation. -/
def wickEightSixListRow (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin) : ℕ :=
  (wickEightSpinList.map fun (t : WickEightSpin) ↦ 2 ^ (7 - wickEightLength t) * u t ^ (4 - i) *
    6 ^ (i * (7 - wickEightLength fun x ↦ s.symm (t x)))).sum

theorem wickEightSixListRow_eq (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin) :
    wickEightSixListRow u i s = wickEightSixRowNumerator u i s := by
  unfold wickEightSixListRow wickEightSixRowNumerator
  rw [← wickEightSpinList_toFinset, List.sum_toFinset _ wickEightSpinList_nodup]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change _ * _ * 6 ^ (i * (7 - wickEightLength ((s⁻¹ * t : WickEightSpin) : Fin 8 → Fin 8))) = _
  rw [wickEightLength_eq, wickEightLength_eq, wickSpinDistance]

end PEPSProofs.ReadoutBorn

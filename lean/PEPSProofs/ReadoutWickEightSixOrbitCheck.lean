import PEPSProofs.ReadoutWickEightPackedRelabelingData
import PEPSProofs.ReadoutWickEightPackedCount
import PEPSProofs.ReadoutWickEightSixData

/-! Check the gauge entries against their allowed orbits, including the
boundary charge and the uniform lower bound used at deleted seams. -/

namespace PEPSProofs.ReadoutBorn

private theorem orbitCount_eq (s : WickEightSpin) :
    radixDistinctCount 24 (wickEightOrbitCodes s) = (wickEightOrbit s).card := by
  rw [wickEightOrbit_card_eq_codes]
  apply radixDistinctCount_eq_card
  rintro code hc
  obtain ⟨t, _, rfl⟩ := mem_wickEightOrbitCodes.mp hc
  unfold wickEightPermCode
  change Nat.ofDigits 8 _ < 8 ^ 8
  have h := Nat.ofDigits_lt_base_pow_length (b := 8)
    (l := List.ofFn fun i : Fin 8 ↦ (t i.rev).val) (by decide) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (t i.rev).isLt)
  simpa only [List.length_ofFn] using h

def wickEightSixOrbitCheck (i : Fin wickEightSixData.size) : Bool :=
  let r := wickEightSixRepresentative i
  let a := wickEightSixNumerator i
  let code := wickEightPermCode r
  let orbit := wickEightPackedOrbitCodes wickEightPackedRelabelingData code
  decide (∀ p : Fin 4,
    r (wickEightReplicaIndex p 0) ≠ wickEightReplicaIndex p 0 ∨
      r (wickEightReplicaIndex p 1) ≠ wickEightReplicaIndex p 1) &&
    decide (68980 ≤ a ∧ a ≤ 10000000 ∧ 10000000 ≤ a * 6 ^ (wickEightPackedLength code - 2)) &&
    (orbit.min? == some code) && (radixDistinctCount 24 orbit == wickEightSixOrbitSize i)

theorem wickEightSixOrbitCheck_sound (i : Fin wickEightSixData.size) (h : wickEightSixOrbitCheck i = true) :
    let r := wickEightSixRepresentative i
    let a := wickEightSixNumerator i
    r ∈ wickEightSpinStates ∧ (68980 ≤ a ∧ a ≤ 10000000 ∧ 10000000 ≤ a * 6 ^ (wickSpinLength r - 2)) ∧
      wickEightOrbitKey r = some (wickEightPermCode r) ∧ (wickEightOrbit r).card = wickEightSixOrbitSize i := by
  simpa only [wickEightSixOrbitCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    wickEightPackedOrbitCodes_data_eq, orbitCount_eq, wickEightPackedLength_code,
    wickEightOrbitKey,
    and_assoc, wickEightSpinStates, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support] using h

/-- A batch checks just four orbit entries, so a kernel evaluation need not
normalize the full table at once. -/
def wickEightSixCheckBatch (batch : ℕ) : Bool :=
  (List.finRange 4).all fun j ↦ if h : 4 * batch + j.val < wickEightSixData.size then
    wickEightSixOrbitCheck ⟨4 * batch + j.val, h⟩ else true

theorem wickEightSixCheck_of_batch (i : Fin wickEightSixData.size)
    (h : wickEightSixCheckBatch (i.val / 4) = true) : wickEightSixOrbitCheck i = true := by
  let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hindex : 4 * (i.val / 4) + j.val = i.val := by dsimp [j]; omega
  unfold wickEightSixCheckBatch at h
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  have hvalid : 4 * (i.val / 4) + j.val < wickEightSixData.size := by rw [hindex]; exact i.isLt
  rw [dite_eq_left hvalid] at hj
  simpa only [show (⟨4 * (i.val / 4) + j.val, hvalid⟩ : Fin wickEightSixData.size) = i from Fin.ext hindex] using hj

end PEPSProofs.ReadoutBorn

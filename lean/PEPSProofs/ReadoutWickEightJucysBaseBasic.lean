import PEPSProofs.ReadoutWickEightJucysCertificate
import PEPSProofs.ReadoutWickEightSixCachedOrbit
import PEPSProofs.ReadoutWickEightSixGaugeData

/-! Reduce the Jucys–Murphy seed table to allowed-orbit and zero-entry checks. -/

namespace PEPSProofs.ReadoutBorn

/-- A packed spin is allowed when each pair has at least one moved position. -/
def wickEightJucysPackedAllowed (code : ℕ) : Bool :=
  (List.finRange 4).all fun i ↦
    (wickEightPackedDigit code (2 * i.val) != 2 * i.val) ||
      (wickEightPackedDigit code (2 * i.val + 1) != 2 * i.val + 1)

/-- The packed predicate tests exactly the support condition of the Wick spins. -/
theorem wickEightJucysPackedAllowed_code (s : WickEightSpin) :
    wickEightJucysPackedAllowed (wickEightPermCode s) = true ↔ s ∈ wickEightSpinStates := by
  simp only [wickEightJucysPackedAllowed, List.all_eq_true, List.mem_finRange, true_implies,
    wickEightSpinStates, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro i
  have h₀ : wickEightPackedDigit (wickEightPermCode s) (2 * i.val) =
      (s (wickEightReplicaIndex i 0)).val := by
    simpa only [wickEightReplicaIndex, Fin.val_zero, Nat.add_zero] using
      wickEightPackedDigit_code s (wickEightReplicaIndex i 0)
  have h₁ : wickEightPackedDigit (wickEightPermCode s) (2 * i.val + 1) =
      (s (wickEightReplicaIndex i 1)).val :=
    wickEightPackedDigit_code s (wickEightReplicaIndex i 1)
  rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne, h₀, h₁]
  change ((s (wickEightReplicaIndex i 0)).val ≠ (wickEightReplicaIndex i 0).val ∨
    (s (wickEightReplicaIndex i 1)).val ≠ (wickEightReplicaIndex i 1).val) ↔ _
  simp only [Equiv.Perm.mem_support, ne_eq, Fin.ext_iff]

private def baseOrbitValue (i : WickEightSixOrbitIndex) : ℕ × ℕ :=
  let g := wickEightSixNumerator i
  let site := 2 ^ (7 - wickEightPackedLength (wickEightPermCode (wickEightSixRepresentative i)))
  (site * g ^ 3, site * g ^ 2)

/-- Check the same seed value at all cached members of an allowed orbit. -/
def wickEightJucysBaseOrbitCheck (table : WickJucysPackedPairTable) (i : WickEightSixOrbitIndex) : Bool :=
  let expected := baseOrbitValue i
  (wickEightSixCachedOrbit i).all fun code ↦ wickEightJucysPackedRead table code == expected

/-- Check that every packed spin outside the allowed set has zero weight. -/
def wickEightJucysBaseZeroCheck (table : WickJucysPackedPairTable) (code : ℕ) : Bool :=
  if wickEightJucysPackedAllowed code then true else wickEightJucysPackedRead table code == (0,0)

private theorem baseOrbitValue_eq {i : WickEightSixOrbitIndex} {s : WickEightSpin}
    (hs : s ∈ wickEightOrbit (wickEightSixRepresentative i)) :
    baseOrbitValue i = wickEightJucysPackedSeed wickEightSixWeight s := by
  have ha := wickEightOrbit_subset_states (wickEightSixRepresentative_mem i) hs
  have hlen : wickSpinLength s = wickSpinLength (wickEightSixRepresentative i) := by
    obtain ⟨p,u,rfl⟩ := mem_wickEightOrbit_iff.mp hs
    exact wickSpinLength_conj _ _
  rw [baseOrbitValue, wickEightPackedLength_code, wickEightJucysPackedSeed, ite_eq_left ha,
    wickEightSixWeight_eq_of_orbit hs, hlen]

private theorem base_mem_cachedOrbit {i : WickEightSixOrbitIndex} {s : WickEightSpin}
    (hs : s ∈ wickEightOrbit (wickEightSixRepresentative i)) :
    wickEightPermCode s ∈ wickEightSixCachedOrbit i := by
  rw [wickEightSixCachedOrbit_eq, List.mem_dedup, wickEightPackedOrbitCodes_data_eq]
  exact mem_wickEightOrbitCodes.mpr ⟨s, hs, rfl⟩

/-- Orbit checks and zero batches suffice to validate the seed on every actual spin. -/
theorem wickEightJucysBase_correct (table : WickJucysPackedPairTable)
    (horbits : ∀ i, wickEightJucysBaseOrbitCheck table i = true)
    (hzero : ∀ b : Fin 64, wickEightJucysPackedCheckBatch (wickEightJucysBaseZeroCheck table) b.val = true)
    (s : WickEightSpin) :
    wickEightJucysPackedRead table (wickEightPermCode s) = wickEightJucysPackedSeed wickEightSixWeight s := by
  by_cases hs : s ∈ wickEightSpinStates
  · obtain ⟨i, hi⟩ := wickEightSixOrbits_cover hs
    have h := horbits i
    unfold wickEightJucysBaseOrbitCheck at h
    exact (beq_iff_eq.mp (List.all_eq_true.mp h _ (base_mem_cachedOrbit hi))).trans (baseOrbitValue_eq hi)
  · have hn : wickEightJucysPackedAllowed (wickEightPermCode s) = false :=
      Bool.eq_false_iff.mpr (fun hf ↦ hs ((wickEightJucysPackedAllowed_code s).mp hf))
    have h := wickEightJucysPackedCheckBatch_code _ hzero s
    simpa only [wickEightJucysBaseZeroCheck, hn, Bool.false_eq_true, ite_false, beq_iff_eq,
      wickEightJucysPackedSeed, hs] using h

/-- A batch checks four orbits and skips indices past the end of the table. -/
def wickEightJucysBaseOrbitBatch (table : WickJucysPackedPairTable) (batch : ℕ) : Bool :=
  (List.finRange 4).all fun j ↦
    if h : 4 * batch + j.val < wickEightSixData.size then
      wickEightJucysBaseOrbitCheck table ⟨4 * batch + j.val, h⟩
    else true

theorem wickEightJucysBaseOrbitCheck_of_batches (table : WickJucysPackedPairTable)
    (h : ∀ b : Fin 37, wickEightJucysBaseOrbitBatch table b.val = true) (i : WickEightSixOrbitIndex) :
    wickEightJucysBaseOrbitCheck table i = true := by
  have hi : i.val < 148 := i.isLt
  let b : Fin 37 := ⟨i.val / 4, by omega⟩
  let j : Fin 4 := ⟨i.val % 4, by omega⟩
  have hindex : 4 * b.val + j.val = i.val := by dsimp [b,j]; omega
  have hv : 4 * b.val + j.val < wickEightSixData.size := by rw [hindex]; exact i.isLt
  have hb := h b
  unfold wickEightJucysBaseOrbitBatch at hb
  have hj := List.all_eq_true.mp hb j (List.mem_finRange j)
  rw [dite_eq_left hv, show (⟨4 * b.val + j.val, hv⟩ : WickEightSixOrbitIndex) = i from Fin.ext hindex] at hj
  exact hj

end PEPSProofs.ReadoutBorn

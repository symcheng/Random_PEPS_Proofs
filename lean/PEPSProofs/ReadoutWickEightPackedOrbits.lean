import PEPSProofs.ReadoutWickEightPackedLength

/-! Relabel encoded permutations using only their integer digits. -/

namespace PEPSProofs.ReadoutBorn

private def packedConjugate (forward inverse state : ℕ) : ℕ :=
  wickEightPack fun i ↦ wickEightPackedDigit forward (wickEightPackedDigit state (wickEightPackedDigit inverse i))

private theorem packedConjugate_eq (h s : WickEightSpin) :
    packedConjugate (wickEightPermCode h) (wickEightPermCode h.symm) (wickEightPermCode s) =
      wickEightPermCode (MulAut.conj h s) := by
  apply wickEightPack_eq
  intro i
  rw [wickEightPackedDigit_code h.symm i, wickEightPackedDigit_code s (h.symm i),
    wickEightPackedDigit_code h (s (h.symm i))]
  rfl

/-- Codes for the forward and inverse relabeling in each of the 384 choices. -/
def wickEightPackedRelabelings : List (ℕ × ℕ) :=
  (wickPermutationList 4).flatMap fun p ↦ (List.finRange 16).map fun bits ↦
    let h := wickEightPairRelabel p (wickEightWithin bits)
    (wickEightPermCode h, wickEightPermCode h.symm)

/-- The same orbit list computed solely by composition of integer codes. -/
def wickEightPackedOrbitCodes (relabelings : List (ℕ × ℕ)) (state : ℕ) : List ℕ :=
  relabelings.map fun p ↦ packedConjugate p.1 p.2 state

theorem wickEightPackedOrbitCodes_eq (s : WickEightSpin) :
    wickEightPackedOrbitCodes wickEightPackedRelabelings (wickEightPermCode s) = wickEightOrbitCodes s := by
  simp only [wickEightPackedOrbitCodes, wickEightPackedRelabelings, wickEightOrbitCodes, wickEightOrbitList,
    List.map_flatMap, List.map_map]
  refine List.flatMap_congr (l := wickPermutationList 4) ?_
  intro p _
  refine List.map_congr_left ?_
  intro bits _
  exact packedConjugate_eq (wickEightPairRelabel p (wickEightWithin bits)) s

end PEPSProofs.ReadoutBorn

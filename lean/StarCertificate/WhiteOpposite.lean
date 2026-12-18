import Lean
import PEPSProofs.CheckerboardStarTorusWitnessEntry
import StarWitnessChecked

/-! White receivers on opposite spokes of a black center, shape 1.
The table is the generated seven-step certificate. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

/-- The root comes from the same table that was checked block by block. -/
theorem whiteOppositeWitness : Nonempty (IsolatedStarWitness true 1) := by
  obtain ⟨node, hi, _, hd, hu, hc⟩ := starWitnessTable_root
  refine ⟨⟨starWitnessTable, starWitnessTable_checked, 36796, node, hi,
    ⟨false, false, false, (0, 0)⟩, rfl, ?_, ?_, ?_⟩⟩
  · rw [hc]
    decide +kernel
  · rw [hd]
    decide
  · rw [hu]
    have h : roundDown (starPrice false 1) = 298805491 := by decide +kernel
    exact lt_of_lt_of_eq (by decide : 295820764 < 298805491) h.symm

#print axioms starWitnessTable_checked
#print axioms starWitnessTable_root
#print axioms whiteOppositeWitness

open Lean Elab Command in
run_cmd do
  for name in [``starWitnessTable_checked, ``starWitnessTable_root, ``whiteOppositeWitness] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms: {extra}"

end PEPSProofs.ReadoutBorn.CheckerboardStar

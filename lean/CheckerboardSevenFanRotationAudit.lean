import PEPSProofs.CheckerboardSevenFanRotation
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.strand_smul
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_smul
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_part
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_weight
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_slice
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.strand_continuous
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotated_strand
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.continuous_spin

open Lean Elab Command

-- Check the transitive axioms of public project theorems, including imported proof terms.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    if (`PEPSProofs).isPrefixOf name then
      if let .thmInfo _ := info then
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter (fun axiomName ↦ !standard.contains axiomName)
        unless extra.isEmpty do
          throwError m!"{name} uses nonstandard axioms: {extra}"
        count := count + 1
  unless count > 0 do
    throwError "No PEPSProofs theorems found"
  logInfo m!"Checked axioms for {count} PEPSProofs theorem declarations"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm, ``EuclideanSpace.norm_sq_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.strand_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_part, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_part, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_part, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.strand_continuous, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.strand_continuous, ``PiLp.continuous_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotated_strand, ``PEPSProofs.ReadoutBorn.continuous_readoutStarAction),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotated_strand, ``PEPSProofs.ReadoutBorn.SevenBoundary.strand_continuous),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.continuous_spin, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotated_strand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.continuous_spin, ``PiLp.continuous_apply)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for rotation of the marked bond commutes with all unmarked coordinate slices"

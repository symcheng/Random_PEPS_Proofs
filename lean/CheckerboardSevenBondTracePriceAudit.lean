import PEPSProofs.CheckerboardSevenBondTracePrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_cubes
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move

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
    (``PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.angular_inverse_eightThird_le),
    (``PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes, ``PEPSProofs.ReadoutBorn.checkerboardSeven_radial_cube_le_majorant),
    (``PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes, ``PEPSProofs.ReadoutBorn.checkerboardSeven_dimer_inverse_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_cubes, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.radialMajorantQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_cubes, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.angularUpper),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SmallTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_cubes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.zero_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the last scalar and all 15 no-gift conditional moments."

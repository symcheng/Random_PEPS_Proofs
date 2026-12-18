import PEPSProofs.CheckerboardNinePartitions
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.vand_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.weyl_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sector_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fromList_ofFn
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.angular_lintegral
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.angular_nonneg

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sector_cast, ``PEPSProofs.ReadoutBorn.CheckerboardNine.vand_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sector_cast, ``PEPSProofs.ReadoutBorn.CheckerboardNine.weyl_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fromList_ofFn),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sector_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum, ``PEPSProofs.ReadoutBorn.EightDimerCertificate.nodup_partitions),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum, ``PEPSProofs.ReadoutBorn.EightDimerCertificate.ofFn_mem_partitions),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum, ``PEPSProofs.ReadoutBorn.EightDimerCertificate.mem_partitions),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_lintegral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.partition_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_lintegral, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_padded_nat_lintegral)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for padded partition evaluation for every positive Wishart moment"

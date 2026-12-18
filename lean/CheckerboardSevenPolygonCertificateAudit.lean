import PEPSProofs.CheckerboardSevenPolygonCertificate
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 100000

#print axioms PEPSProofs.ReadoutBorn.TenReturnData.packedShiftMemo_cert
#print axioms PEPSProofs.ReadoutBorn.TenReturnData.packedPlusMemo_cert
#print axioms PEPSProofs.ReadoutBorn.closingBatch_verified
#print axioms PEPSProofs.ReadoutBorn.closingCenters_verified
#print axioms PEPSProofs.ReadoutBorn.closingStrips_verified
#print axioms PEPSProofs.ReadoutBorn.polygonSeries_seven

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.TenReturnData.packedShiftMemo_cert,
    ``PEPSProofs.ReadoutBorn.TenReturnData.packedPlusMemo_cert,
    ``PEPSProofs.ReadoutBorn.closingBatch_verified,
    ``PEPSProofs.ReadoutBorn.closingCenters_verified,
    ``PEPSProofs.ReadoutBorn.closingStrips_verified,
    ``PEPSProofs.ReadoutBorn.polygonSeries_seven]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    -- Trace the first complete profile into the two shared recurrence rules.
    (``PEPSProofs.ReadoutBorn.TenReturnData.packedShiftMemo_cert, ``PEPSProofs.ReadoutBorn.packedTerminalColumn_some),
    (``PEPSProofs.ReadoutBorn.TenReturnData.packedPlusMemo_cert, ``PEPSProofs.ReadoutBorn.packedTerminalCount_succ_certificate),
    (``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_19_0, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedProof_19_0_0),
    (``PEPSProofs.ReadoutBorn.ClosingBatch.packedProof_19_0_0, ``PEPSProofs.ReadoutBorn.TenReturnData.packedPlusMemo_cert),
    (``PEPSProofs.ReadoutBorn.ClosingBatch.packedProof_19_0_0, ``PEPSProofs.ReadoutBorn.TenReturnData.packedShiftMemo_cert),
    (``PEPSProofs.ReadoutBorn.closingBatch_verified, ``PEPSProofs.ReadoutBorn.closingBatchCheck),
    (``PEPSProofs.ReadoutBorn.closingBatch_verified, ``PEPSProofs.ReadoutBorn.closingCenterValues),
    (``PEPSProofs.ReadoutBorn.closingBatch_verified, ``PEPSProofs.ReadoutBorn.closingStripValues),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.closingCenters_of_table),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.closingBatch_verified),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_19_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_21_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_23_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_25_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_27_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_29_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_31_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_33_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_35_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_37_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_39_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_41_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_43_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_45_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_47_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_49_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_51_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_53_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_55_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_57_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_59_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_61_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_63_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_65_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_67_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_69_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_71_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_73_0),
    (``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_75_0),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.closingStrips_of_table),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.closingBatch_verified),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_55_0),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_55_1),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_55_2),
    (``PEPSProofs.ReadoutBorn.closingStrips_verified, ``PEPSProofs.ReadoutBorn.ClosingBatch.packedRoot_eq_55_3),
    (``PEPSProofs.ReadoutBorn.polygonSeries_seven, ``PEPSProofs.ReadoutBorn.closingCenters_verified),
    (``PEPSProofs.ReadoutBorn.polygonSeries_seven, ``PEPSProofs.ReadoutBorn.closingStrips_verified),
    (``PEPSProofs.ReadoutBorn.polygonSeries_seven, ``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for all directional profiles and the final series"

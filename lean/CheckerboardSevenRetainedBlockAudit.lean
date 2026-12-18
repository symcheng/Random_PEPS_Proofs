import PEPSProofs.CheckerboardSevenRetainedBlock
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_rotate
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_contraction
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows, ``QICLean.ComplexGaussian.coordinate_apply),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate, ``PEPSProofs.coordinate_gaussianRotateRows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate, ``Unitary.coe_mul_star_self),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos, ``Matrix.posSemidef_self_mul_conjTranspose),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_trace, ``Matrix.trace_mul_comm),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_contraction, ``Finset.measurable_fun_sum),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_contraction, ``Measurable.eval_matrix),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_contraction),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_rotate),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block, ``PEPSProofs.gaussianRotateRows_measurePreserving)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Gram-conditioned Gaussian transfer"

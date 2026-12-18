import Inventory
import Paths
import Audit
import PEPSProofs.CheckerboardSevenBondSeedJoint
import PEPSProofs.CheckerboardSevenFanTariff
import ThroughSeven
import Contracts
import CostBounds
import Measurement
import Grouping
import SuccessEvents
import JointSampling
import SparseRates
import Registers
import FlagshipPaper

-- The module inventory and reference traversal reuse the release kernel audits.
-- All named entries must be genuine theorems in the combined environment.
open Lean Elab Command

example : PEPSProofs.ReadoutBorn.CheckerboardPaperStatement :=
  PEPSProofs.ReadoutBorn.checkerboard_joint_paper

set_option maxHeartbeats 0 in
run_cmd do
  let some path ← IO.getEnv "PEPS_AUDIT_ROOTS" | throwError "Missing audit roots"
  let roots ← IO.FS.lines path
  unless roots.size == 127 do throwError "Incomplete flagship audit"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for line in roots do
    let n := line.toName
    let decl ← getConstInfo n
    unless decl matches .thmInfo _ do throwError m!"Not a theorem {n}"
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun ax ↦ allowed.contains ax) do
      throwError m!"Nonstandard axioms {n} {axioms}"
    IO.println s!"PEPS_ENTRY\t{n}\t{axioms}"

set_option maxHeartbeats 0
#audit_project
#audit_paths

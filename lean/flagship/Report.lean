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

/-!
Stand-alone dependency report. Use exactly the environment, ordered roots and
module list of AuditAll.lean. Include direct references in types and proofs,
including private names, when their owner belongs to the audited project.
-/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some mods ← IO.getEnv "PEPS_AUDIT_MODULES" | throwError "Missing module list"
  let some path ← IO.getEnv "PEPS_AUDIT_ROOTS" | throwError "Missing roots"
  let mut project : Std.HashSet Name := {}
  for line in ← IO.FS.lines mods do
    project := project.insert line.toName
  let roots ← IO.FS.lines path
  unless roots.size == 127 && project.size == 4303 do throwError "Unexpected selection"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for line in roots do
    let n := line.toName
    let decl ← getConstInfo n
    unless decl matches .thmInfo _ do throwError m!"Not a theorem {n}"
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a ↦ allowed.contains a) do throwError m!"Bad axioms {n} {axioms}"
    logInfo m!"Axioms\t{n}\t{axioms}"
    logInfo m!"Statement {n}\n{decl.type}\nEndStatement"
    for dep in decl.getUsedConstantsAsSet.toArray.qsort Name.quickLt do
      let some i := env.getModuleIdxFor? dep | continue
      let owner := env.header.moduleNames[i]!
      unless project.contains owner do continue
      let info ← getConstInfo dep
      let kind := if info matches .thmInfo _ then "theorem" else "constant"
      logInfo m!"Edge\t{n}\t{dep}\t{kind}\t{owner}"
  logInfo m!"Checked {roots.size} audited declarations"

#print PEPSProofs.ReadoutBorn.CheckerboardPaperStatement
#print PEPSProofs.ReadoutBorn.CheckerboardPaperAt
#print PEPSProofs.LowCorner.Response
#print PEPSProofs.Flagship.Paper.NormApproximation
#print PEPSProofs.Flagship.Paper.ObservableApproximation

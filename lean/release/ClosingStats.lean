import Lean
import PEPSProofs.CheckerboardSevenPolygonCertificate

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Count distinct cells reached from the two verified closing statements.
-- Sharing matters because a cell can occur along many paths.
run_cmd do
  let mut todo : Array Name := #[
    ``PEPSProofs.ReadoutBorn.closingCenters_verified, ``PEPSProofs.ReadoutBorn.closingStrips_verified]
  let mut seen : Std.HashSet Name := {}
  let mut cells : Nat := 0
  let mut values : Nat := 0
  let mut transitions : Nat := 0
  let mut roots : Nat := 0
  let mut links : Nat := 0
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let decl ← getConstInfo n
    if let .str _ suffix := n then
      if suffix.startsWith "packedProof_" then cells := cells + 1
      if suffix.startsWith "packedValue_" then values := values + 1
      if suffix.startsWith "packedTransition_" then transitions := transitions + 1
      if suffix.startsWith "packedRoot_eq_" then roots := roots + 1
    for dep in decl.getUsedConstantsAsSet do
      if (`PEPSProofs.ReadoutBorn.ClosingBatch).isPrefixOf dep then
        links := links + 1
        if !seen.contains dep then todo := todo.push dep
  logInfo m!"ProfileDAG {roots} roots, {cells} cells, {values} shared values, {transitions} transitions, {links} edges"
  unless roots == 32 && cells == 217764 && transitions == 4935 do
    throwError "Incomplete closing profiles"

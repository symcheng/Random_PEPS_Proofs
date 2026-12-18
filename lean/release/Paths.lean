import Lean

/-! Shortest paths from main-text entry points to project modules.

A reference is an occurrence in a declaration's type or value, as
reported by Lean. We keep one witness per reachable project module and
all intermediate declarations on that path. Imports alone create no
edges. External libraries are leaves outside the project search. -/

open Lean Elab Command

namespace PEPSPaths

private def owner? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i]!

private structure Node where
  name : Name
  parent : Nat
  depth : Nat
  mod : Name
  thm : Bool
  deriving Inhabited

private def walk (env : Environment) (project : Std.HashSet Name) (root : Name) :
    CommandElabM Unit := do
  let some first := owner? env root | throwError "Missing root: {root}"
  unless project.contains first do throwError "External root: {root}"
  unless (← getConstInfo root) matches .thmInfo _ do throwError "Expected a theorem: {root}"
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut modules : Std.HashSet Name := {}
  let mut keep : Std.HashSet Nat := {}
  let mut queue : Array Node := #[⟨root, 0, 0, first, true⟩]
  let mut pos := 0
  while pos < queue.size do
    let item := queue[pos]!
    let info ← getConstInfo item.name
    -- A module is represented by the first declaration reached in BFS order.
    if !modules.contains item.mod then
      modules := modules.insert item.mod
      let mut i := pos
      while !keep.contains i do
        keep := keep.insert i
        i := queue[i]!.parent
    let deps := info.getUsedConstantsAsSet.toArray.qsort Name.quickLt
    for dep in deps do
      if seen.contains dep then continue
      seen := seen.insert dep
      let some m := owner? env dep | continue
      if !project.contains m then continue
      let thm := (← getConstInfo dep) matches .thmInfo _
      queue := queue.push ⟨dep, pos, item.depth + 1, m, thm⟩
    pos := pos + 1
  for i in keep.toArray.qsort (· < ·) do
    let item := queue[i]!
    let via := if i == 0 then "-" else queue[item.parent]!.name.toString
    let kind := if item.thm then "theorem" else "constant"
    IO.println s!"PEPS_LINK\t{root}\t{item.depth}\t{item.name}\t{via}\t{item.mod}\t{kind}"
  IO.println s!"PEPS_REACHED\t{root}\t{queue.size}\t{modules.size}\t{keep.size}"

elab "#audit_paths" : command => do
  let env ← getEnv
  let some src ← IO.getEnv "PEPS_AUDIT_MODULES" | throwError "Missing project list"
  let some entries ← IO.getEnv "PEPS_AUDIT_ROOTS" | throwError "Missing entry points"
  let mut project : Std.HashSet Name := {}
  for line in ← IO.FS.lines src do
    project := project.insert line.toName
  for line in ← IO.FS.lines entries do
    if line.toName.toString != line then throwError "Invalid name: {line}"
    walk env project line.toName

end PEPSPaths

import Lean

/-!
Run `#audit_project` in a separate, non-`module` driver importing this file and
the compiled project. Set `PEPS_AUDIT_MODULES` to a text file containing one
full module name per line. The caller derives this list from the sources,
including generated files, independently of what the driver imports.

Each TSV row starts with PEPS_MODULE, followed by the module name, declaration
count, theorem count and private theorem count (a subset). The check applies
to every declaration including definitions. PEPS_TOTAL
uses the same columns with the module count in place of the module name.
-/

open Lean Elab Command

namespace PEPSInventory

private def readModules (env : Environment) : CommandElabM (Array (String × ModuleIdx)) := do
  let some path ← IO.getEnv "PEPS_AUDIT_MODULES"
    | throwError "Set PEPS_AUDIT_MODULES to the project module list"
  let lines ← IO.FS.lines path
  if lines.isEmpty then throwError "Empty project module list"
  let mut names : Std.HashSet Name := {}
  let mut modules := #[]
  for line in lines.qsort (· < ·) do
    let name := line.toName
    if name.isAnonymous || name.toString != line then
      throwError "Invalid module name in project list: {line}"
    if names.contains name then throwError "Duplicate module in project list: {line}"
    let some idx := env.getModuleIdx? name
      | throwError "Listed module was not imported: {line}"
    names := names.insert name
    modules := modules.push (line, idx)
  -- The Star modules have top-level names. In the import DAG, every module
  -- downstream of PEPSProofs must be listed, including all intermediate nodes.
  for mod in env.header.modules, data in env.header.moduleData do
    let required := (`PEPSProofs).isPrefixOf mod.module ||
      data.imports.any (fun dep => names.contains dep.module)
    if names.contains mod.module then
      unless required do throwError "Unrelated module in project list: {mod.module}"
      unless mod.hasData && mod.importAll do
        throwError "Private declarations unavailable for {mod.module}"
    else if required then
      throwError "Imported project module missing from list: {mod.module}"
  return modules

private structure Counts where
  declarations : Nat := 0
  theorems : Nat := 0
  privateTheorems : Nat := 0

private def auditModule (env : Environment) (idx : ModuleIdx) : CommandElabM Counts := do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut counts : Counts := {}
  -- Only read the selected modules' constant tables. Lean can realize the
  -- same auxiliary theorem in several imports, so count it at its owner.
  for info in env.header.moduleData[idx]!.constants do
    if let .axiomInfo ax := info then
      throwError "Project axiom in {env.header.moduleNames[idx]!}: {ax.name}"
    if env.getModuleIdxFor? info.name != some idx then continue
    counts := { counts with declarations := counts.declarations + 1 }
    -- Lean 4.36 computes transitive dependencies when exporting a module.
    -- Include constants not reached from any theorem, such as stand-alone definitions.
    let axioms ← Lean.collectAxioms info.name
    let extra := axioms.filter (fun ax => !standard.contains ax)
    unless extra.isEmpty do
      throwError "{env.header.moduleNames[idx]!} / {info.name} uses nonstandard axioms: {extra}"
    if let .thmInfo thm := info then
      counts := { counts with theorems := counts.theorems + 1 }
      if isPrivateName thm.name then
        counts := { counts with privateTheorems := counts.privateTheorems + 1 }
  return counts

private def formatRow (tag key : String) (c : Counts) : String :=
  s!"{tag}\t{key}\t{c.declarations}\t{c.theorems}\t{c.privateTheorems}"

elab "#audit_project" : command => do
  let env ← getEnv
  let modules ← readModules env
  let mut total : Counts := {}
  let mut rows := #[]
  for (name, idx) in modules do
    let c ← auditModule env idx
    total := {
      declarations := total.declarations + c.declarations
      theorems := total.theorems + c.theorems
      privateTheorems := total.privateTheorems + c.privateTheorems
    }
    rows := rows.push (formatRow "PEPS_MODULE" name c)
  if total.theorems == 0 then throwError "No project theorems found"
  for row in rows do IO.println row
  IO.println (formatRow "PEPS_TOTAL" (toString modules.size) total)

end PEPSInventory

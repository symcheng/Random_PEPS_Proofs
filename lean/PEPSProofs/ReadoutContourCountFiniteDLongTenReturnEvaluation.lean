import Lean
import PEPSProofs.ReadoutContourCountFiniteDLongPackedEndpoint
import PEPSProofs.ReadoutContourCountFiniteDLongTenReturnData

/-! Compile the reachable packed recurrence into shared definitions.
The generator adds kernel-checked equalities for each reachable entry.
Numerical evaluation can then share these definitions instead of
expanding the recurrence tree. -/

namespace PEPSProofs.ReadoutBorn.TenReturnData

open Lean Meta Elab Command

private def stateAt (s : ℕ) : Fin states := ⟨s % states, Nat.mod_lt _ (by decide)⟩
private def headingAt (h : ℕ) : Fin 4 := ⟨h % 4, Nat.mod_lt _ (by decide)⟩
private def relativeAt (r : ℕ) : Fin 3 := ⟨r % 3, Nat.mod_lt _ (by decide)⟩

private structure Cell where
  value : Expr
  certified : Expr

private structure BuildState where
  cells : Std.HashMap (ℕ × ℕ × ℕ) Cell := {}
  values : Std.HashMap Expr Expr := {}
  transitions : Std.HashMap (ℕ × ℕ) Expr := {}

private abbrev BuildM := StateT BuildState MetaM

private def stateExpr (s : ℕ) : Expr := mkApp (mkConst ``stateAt) (mkNatLit s)
private def headingExpr (h : ℕ) : Expr := mkApp (mkConst ``headingAt) (mkNatLit h)
private def relativeExpr (r : ℕ) : Expr := mkApp (mkConst ``relativeAt) (mkNatLit r)

private def stateType := mkApp (mkConst ``Fin) (mkConst ``states)
private def nextType := mkApp (mkConst ``Option [.zero]) stateType

private def natEq (lhs rhs : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) lhs rhs

private def rowApp (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst name [.zero]) (#[stateType] ++ args)

private structure Packing where
  scopeName : Name
  width : ℕ
  stride : ℕ
  terminal : Option Name := none
  keep : ℕ → Bool := fun _ ↦ true

private def stepShift (cfg : Packing) (h : ℕ) : ℕ :=
  cfg.width * packedStepIndex cfg.stride (headingAt h)

private def packedArgs (cfg : Packing) (args : Array Expr) : Array Expr :=
  match cfg.terminal with
  | none => args
  | some name => #[mkConst name] ++ args

private def addValueDecl (name : Name) (value : Expr) : MetaM Unit :=
  addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value,
    hints := .regular 1, safety := .safe })

private def addProofDecl (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

private def saveValue (cfg : Packing) (value : Expr) : BuildM Expr := do
  let store ← get
  if let some known := store.values[value]? then
    return known
  let name := cfg.scopeName.str s!"packedValue_{store.values.size}"
  liftM (addValueDecl name value)
  let constant := mkConst name
  modify fun st ↦ { st with values := st.values.insert value constant }
  return constant

private def certifyTransition (cfg : Packing) (next : Expr) (s r t : ℕ) : BuildM Expr := do
  let key := (s, r)
  if let some proof := (← get).transitions[key]? then
    return proof
  let expected := if t < states then mkApp2 (mkConst ``Option.some [.zero]) stateType (stateExpr t)
    else mkApp (mkConst ``Option.none [.zero]) stateType
  let type := mkApp3 (mkConst ``Eq [.succ .zero]) nextType
    (mkApp2 next (stateExpr s) (relativeExpr r)) expected
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) nextType expected
  let name := cfg.scopeName.str s!"packedTransition_{s}_{r}"
  liftM (addProofDecl name type proof)
  let certified := mkConst name
  modify fun st ↦ { st with transitions := st.transitions.insert key certified }
  return certified

private def buildCell (cfg : Packing) (next : Expr) : ℕ → ℕ → ℕ → BuildM Cell
  | 0, _, h => do
    let v := mkNatLit (if cfg.keep h then 1 else 0)
    return ⟨v, ← liftM (mkEqRefl v)⟩
  | k + 1, s, h => do
    let key := (k + 1, s, h)
    if let some cell := (← get).cells[key]? then
      return cell
    let sExpr := stateExpr s
    let hExpr := headingExpr h
    let width := mkNatLit cfg.width
    let stride := mkNatLit cfg.stride
    let remaining := mkNatLit k
    let mut values := #[]
    let mut proofs := #[]
    for r in [0:3] do
      let rExpr := relativeExpr r
      let t := nextOrdinal s r
      let args := packedArgs cfg #[next, width, stride, remaining, sExpr, hExpr, rExpr]
      let eqNext ← certifyTransition cfg next s r t
      if t < states then
        let d := (h + r + 3) % 4
        let tExpr := stateExpr t
        let dExpr := headingExpr d
        let child ← buildCell cfg next k t d
        let packed := mkApp2 (mkConst ``Nat.shiftLeft) child.value (mkNatLit (stepShift cfg d))
        let eqTurn := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Fin) (mkNatLit 4)) dExpr
        let cert := rowApp (if cfg.terminal.isSome then ``packedTerminalColumn_some else ``packedEndpointColumn_some)
          (args ++ #[tExpr, dExpr, child.value, eqNext, eqTurn, child.certified])
        values := values.push packed
        proofs := proofs.push cert
      else
        let cert := rowApp (if cfg.terminal.isSome then ``packedTerminalColumn_none else ``packedEndpointColumn_none) (args.push eqNext)
        values := values.push (mkNatLit 0)
        proofs := proofs.push cert
    let expression := mkApp2 (mkConst ``Nat.add)
      (mkApp2 (mkConst ``Nat.add) values[0]! values[1]!) values[2]!
    let value ← saveValue cfg expression
    let proof := rowApp (if cfg.terminal.isSome then ``packedTerminalCount_succ_certificate else ``packedEndpointCount_succ_certificate)
      (packedArgs cfg (#[next, width, stride, remaining, sExpr, hExpr] ++ values ++ proofs))
    let lhs := rowApp (if cfg.terminal.isSome then ``packedTerminalCount else ``packedEndpointCount)
      (packedArgs cfg #[next, width, stride, mkNatLit (k + 1), sExpr, hExpr])
    let type := natEq lhs value
    let name := cfg.scopeName.str s!"packedProof_{k + 1}_{s}_{h}"
    liftM (addProofDecl name type proof)
    let cell := ⟨value, mkConst name⟩
    modify fun st ↦ { st with cells := st.cells.insert key cell }
    return cell

/-- Share the recurrence proof across all requested roots. The executable
filter supplies candidates only. The kernel also checks the base cases
against the named terminal predicate, through the column equalities. -/
def certifyPackedEndpoints (scopeName : Name) (width stride : ℕ)
    (roots : Array (ℕ × ℕ)) (terminal : Option Name := none)
    (keep : ℕ → Bool := fun _ ↦ true) : MetaM Unit := do
  let cfg : Packing := ⟨scopeName, width, stride, terminal, keep⟩
  let next ← mkAppM ``ContourMemoryData.next #[mkConst ``data]
  let mut st : BuildState := {}
  for (k, heading) in roots do
    let (cell, st') ← (buildCell cfg next k 0 heading).run st
    st := st'
    let valueName := scopeName.str s!"packedRoot_{k}_{heading}"
    addValueDecl valueName cell.value
    let lhs := rowApp (if terminal.isSome then ``packedTerminalCount else ``packedEndpointCount)
      (packedArgs cfg #[next, mkNatLit width, mkNatLit stride, mkNatLit k, stateExpr 0, headingExpr heading])
    let type ← mkEq lhs (mkConst valueName)
    addProofDecl (scopeName.str s!"packedRoot_eq_{k}_{heading}") type cell.certified

/-- Add the four shared root entries and their checked recurrence equalities. -/
elab "certify_ten_return_endpoints " depth:num : command => do
  let roots := (Array.range 4).map fun h ↦ (depth.getNat, h)
  liftTermElabM <| certifyPackedEndpoints `PEPSProofs.ReadoutBorn.TenReturnData 30 19 roots

end PEPSProofs.ReadoutBorn.TenReturnData

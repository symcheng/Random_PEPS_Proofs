import PEPSProofs.CheckerboardSevenPolygonPacked

/-! Kernel certificates for the 32 closing profiles. The endpoint
recurrence supplies the column and row rules. Here their conclusions
use named operations with explicit offsets and levels. This keeps comparison
of a proof with its declared type local to one row. Only the final batch
comparison needs the (large) numerical values of the profiles. -/

namespace PEPSProofs.ReadoutBorn.TenReturnData

open Lean Meta

/-- Name a shift without expanding the integer value being shifted. -/
def packedShiftMemo (v t : ℕ) : ℕ := Nat.shiftLeft v t

theorem packedShiftMemo_cert {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3) (t : State) (d : Fin 4) (value : ℕ)
    (hn : next s r = some t) (hd : turn h r = d)
    (hv : packedTerminalCount good next width stride k t d = value)
    (offset : ℕ) (ho : width * packedStepIndex stride d = offset) :
    packedTerminalColumn good next width stride k s h r = packedShiftMemo value offset := by
  rw [← ho]
  exact packedTerminalColumn_some good next width stride k s h r t d value hn hd hv

/-- Keep the three checked child values as a single expression until the batch test. -/
def packedPlusMemo (a b c : ℕ) : ℕ := Nat.add (Nat.add a b) c

theorem packedPlusMemo_cert {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (a b c : ℕ)
    (hA : packedTerminalColumn good next width stride k s h 0 = a)
    (hB : packedTerminalColumn good next width stride k s h 1 = b)
    (hC : packedTerminalColumn good next width stride k s h 2 = c)
    (level : ℕ) (hl : k + 1 = level) :
    packedTerminalCount good next width stride level s h = packedPlusMemo a b c := by
  rw [← hl]
  exact packedTerminalCount_succ_certificate good next width stride k s h a b c hA hB hC

private def stateAt (s : ℕ) : Fin states := ⟨s % states, Nat.mod_lt _ (by decide)⟩
private def headingAt (h : ℕ) : Fin 4 := ⟨h % 4, Nat.mod_lt _ (by decide)⟩
private def relativeAt (r : ℕ) : Fin 3 := ⟨r % 3, Nat.mod_lt _ (by decide)⟩

private def atLit (fn : Name) (n : ℕ) := mkApp (mkConst fn) (mkNatLit n)
private def stateType := mkApp (mkConst ``Fin) (mkConst ``states)
private def refl (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x

private def declareValue (name : Name) (value : Expr) : MetaM Expr := do
  addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value,
    hints := .abbrev, safety := .safe })
  return mkConst name

private def certify (name : Name) (ty lhs rhs proof : Expr) : MetaM Expr := do
  let type := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  return mkConst name

private structure ClosingCache where
  transitions : PersistentHashMap (ℕ × ℕ) Expr := {}
  cells : PersistentHashMap (ℕ × ℕ × ℕ) (Expr × Expr) := {}
  values : PersistentHashMap Expr Expr := {}
  valueCount : ℕ := 0

private abbrev Build := StateT ClosingCache MetaM

/-- A transition read from the table is a candidate. Its certificate
reduces the actual transition of the ten-return automaton in the kernel. -/
private def transition (ns : Name) (next : Expr) (s r t : ℕ) : Build Expr := do
  if let some proof := (← get).transitions.find? (s, r) then return proof
  let rhs := if t < states then
      mkApp2 (mkConst ``Option.some [.zero]) stateType (atLit ``stateAt t)
    else mkApp (mkConst ``Option.none [.zero]) stateType
  let ty := mkApp (mkConst ``Option [.zero]) stateType
  let lhs := mkApp2 next (atLit ``stateAt s) (atLit ``relativeAt r)
  let proof ← liftM (certify (ns.str s!"packedTransition_{s}_{r}") ty lhs rhs (refl ty rhs))
  modify fun st ↦ { st with transitions := st.transitions.insert (s, r) proof }
  return proof

private def intern (ns : Name) (row : Expr) : Build Expr := do
  let st ← get
  if let some value := st.values.find? row then return value
  let value ← liftM (declareValue (ns.str s!"packedValue_{st.valueCount}") row)
  set { st with values := st.values.insert row value, valueCount := st.valueCount + 1 }
  return value

/-- Return the name of a profile and a proof of equality to the original
packed recurrence. At depth zero the next column checks the heading test. -/
private def visitClosing (ns : Name) (next : Expr) : ℕ → ℕ → ℕ → Build (Expr × Expr)
  | 0, _, h => do
    let x := mkNatLit (if closingHeading (headingAt h) then 1 else 0)
    return (x, refl (mkConst ``Nat) x)
  | k + 1, s, h => do
    let key := (k + 1, s, h)
    if let some pair := (← get).cells.find? key then return pair
    let parametersForRow := #[stateType, mkConst ``closingHeading, next, mkNatLit 120, mkNatLit 76]
    let args := parametersForRow ++ #[mkNatLit k, atLit ``stateAt s, atLit ``headingAt h]
    let mut values := #[]
    let mut proofs := #[]
    for r in [0:3] do
      let t := nextOrdinal s r
      let hn ← transition ns next s r t
      let col := args.push (atLit ``relativeAt r)
      if t < states then
        let d := (h + r + 3) % 4
        let (child, hc) ← visitClosing ns next k t d
        let offset := mkNatLit (120 * packedStepIndex 76 (headingAt d))
        let hd := refl (atLit ``Fin 4) (atLit ``headingAt d)
        values := values.push (mkApp2 (mkConst ``packedShiftMemo) child offset)
        proofs := proofs.push (mkAppN (mkConst ``packedShiftMemo_cert [.zero])
          (col ++ #[atLit ``stateAt t, atLit ``headingAt d, child, hn, hd, hc, offset,
            refl (mkConst ``Nat) offset]))
      else
        values := values.push (mkNatLit 0)
        proofs := proofs.push (mkAppN (mkConst ``packedTerminalColumn_none [.zero]) (col.push hn))
    let value ← intern ns (mkAppN (mkConst ``packedPlusMemo) values)
    let level := mkNatLit (k + 1)
    let proof := mkAppN (mkConst ``packedPlusMemo_cert [.zero])
      (args ++ values ++ proofs ++ #[level, refl (mkConst ``Nat) level])
    let lhs := mkAppN (mkConst ``packedTerminalCount [.zero])
      (parametersForRow ++ #[level, atLit ``stateAt s, atLit ``headingAt h])
    let checked ← liftM (certify (ns.str s!"packedProof_{k + 1}_{s}_{h}") (mkConst ``Nat) lhs value proof)
    modify fun st ↦ { st with cells := st.cells.insert key (value, checked) }
    return (value, checked)

/-- All roots share one cache. The published equalities mention the original
function `closingRoot`, so a wrong width, stride, start state or terminal
predicate cannot silently alter the goal. -/
def certifyClosingBatch (ns : Name) (roots : Array (ℕ × ℕ)) : MetaM Unit := do
  let next ← mkAppM ``ContourMemoryData.next #[mkConst ``data]
  let mut cache : ClosingCache := {}
  for (k, h) in roots do
    let ((value, proof), st) ← (visitClosing ns next k 0 h).run cache
    cache := st
    let root ← declareValue (ns.str s!"packedRoot_{k}_{h}") value
    let lhs := mkApp2 (mkConst ``closingRoot) (mkNatLit k) (atLit ``headingAt h)
    discard <| certify (ns.str s!"packedRoot_eq_{k}_{h}") (mkConst ``Nat) lhs root proof

end PEPSProofs.ReadoutBorn.TenReturnData

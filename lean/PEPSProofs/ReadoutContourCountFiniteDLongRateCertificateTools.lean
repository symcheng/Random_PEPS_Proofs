import Lean
import PEPSProofs.ReadoutContourCountFiniteDLongRateGenerator

/-! Compact decimal-free source tables and checked finite ranges. The
generator emits packed constants in balanced lookup trees. The
certificate tactic submits ordinary kernel equalities for bounded
ranges and joins them without evaluating the full range at once. -/

namespace PEPSProofs.ReadoutBorn.LongRateCertificate

open Lean Meta Elab Command

def pickBank (limit : Nat) (left right : Nat → Nat) (i : Nat) : Nat :=
  if i < limit then left i else right i

def readPackedTable (banks : Nat → Nat) (width bankSize index : Nat) : Nat :=
  (banks (index / bankSize) >>> (width * (index % bankSize))) % 2 ^ width

def checkedSpan (check : Nat → Bool) (start count : Nat) : Bool :=
  (List.range' start count).all check

theorem checkedSpan_join (check : Nat → Bool) (start left right : Nat)
    (hLeft : checkedSpan check start left = true)
    (hRight : checkedSpan check (start + left) right = true) :
    checkedSpan check start (left + right) = true := by
  unfold checkedSpan at *
  rw [← List.range'_append_1, List.all_append, hLeft, hRight]
  rfl

theorem checkedSpan_at {check : Nat → Bool} {start count i : Nat}
    (h : checkedSpan check start count = true) (hStart : start ≤ i) (hEnd : i < start + count) :
    check i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hStart, hEnd⟩)

private def natType : Expr := mkConst ``Nat
private def tableType := Expr.forallE .anonymous natType natType .default

private def declareValue (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular 1, safety := .safe })

private def declareProof (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

private def packBanks (fields : Array Nat) (width bankSize : Nat) : Array Nat := Id.run do
  let mut banks := #[]
  let mut value := 0
  for i in [0:fields.size] do
    value := value + (fields[i]! <<< (width * (i % bankSize)))
    if i % bankSize + 1 == bankSize then
      banks := banks.push value
      value := 0
  if fields.size % bankSize != 0 then
    banks := banks.push value
  return banks

private partial def emitBankTree (name : Name) (banks : Array Nat) (start count : Nat) : MetaM Expr := do
  let defName := name.str s!"bank_{start}_{count}"
  if count ≤ 1 then
    declareValue defName tableType (.lam `i natType (mkNatLit banks[start]!) .default)
  else
    let half := count / 2
    let left ← emitBankTree name banks start half
    let right ← emitBankTree name banks (start + half) (count - half)
    declareValue defName tableType (mkApp3 (mkConst ``pickBank) (mkNatLit (start + half)) left right)
  return mkConst defName

private def emitTable (name : Name) (fields : Array Nat) (width bankSize : Nat) : MetaM Unit := do
  if fields.any (fun x ↦ x ≥ 2 ^ width) then
    throwError "Packed field exceeds its width in {name}"
  let banks := packBanks fields width bankSize
  let lookup ← emitBankTree name banks 0 banks.size
  declareValue name tableType (mkApp3 (mkConst ``readPackedTable) lookup (mkNatLit width) (mkNatLit bankSize))

/-- Emit the concrete order-sixteen data and the 22-step counting seed. -/
elab "emit_sixteen_return_rate_tables" : command => do
  let ns ← getCurrNamespace
  liftTermElabM do
    let candidate := LongRateGenerator.generate 16 22
    declareValue (ns.str "rawStates") natType (mkNatLit candidate.raw.size)
    declareValue (ns.str "countStates") natType (mkNatLit candidate.quotient.size)
    declareValue (ns.str "rootClass") natType (mkNatLit candidate.rootClass)
    emitTable (ns.str "rawField") candidate.raw 120 64
    emitTable (ns.str "quotientField") candidate.quotient 48 64
    emitTable (ns.str "seedField") candidate.seedRows 40 64

private def checkedSpanType (check : Expr) (start count : Nat) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
    (mkApp3 (mkConst ``checkedSpan) check (mkNatLit start) (mkNatLit count)) (mkConst ``Bool.true)

private partial def certifySpan (name : Name) (check : Expr) (start count chunk : Nat) : MetaM Expr := do
  let lemmaName := name.str s!"range_{start}_{count}"
  let proof ←
    if count ≤ chunk then
      pure (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
    else do
      let mid := count / 2
      let left ← certifySpan name check start mid chunk
      let right ← certifySpan name check (start + mid) (count - mid) chunk
      pure (mkAppN (mkConst ``checkedSpan_join)
        #[check, mkNatLit start, mkNatLit mid, mkNatLit (count - mid), left, right])
  declareProof lemmaName (checkedSpanType check start count) proof
  return mkConst lemmaName

/-- Check a finite Boolean predicate in separately kernel-verified ranges. -/
elab "certify_rate_check " check:ident " on " count:num " in " "chunks " "of " chunk:num " as " result:ident : command => do
  let name := (← getCurrNamespace) ++ result.getId
  liftTermElabM do
    let predicateType := Expr.forallE .anonymous natType (mkConst ``Bool) .default
    let expression ← Term.elabTerm check (some predicateType)
    let proof ← certifySpan name expression 0 count.getNat (max 1 chunk.getNat)
    declareProof name (checkedSpanType expression 0 count.getNat) proof

end PEPSProofs.ReadoutBorn.LongRateCertificate

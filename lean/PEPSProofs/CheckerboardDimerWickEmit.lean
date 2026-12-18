import PEPSProofs.CheckerboardDimerWickTable
import Lean

/-! Generate candidate data only. The elaborator returns an ordinary
tree expression. Its correctness is checked separately in the kernel by
WickTree.all and the theorem WickTree.sound. -/

namespace PEPSProofs.ReadoutBorn

open Lean

/-- Padded partitions of the maximum order give the keys of every
smaller order by removing padding and fixed points. -/
private def wickEntries (D b degree : ℕ) : List (List ℕ × ℚ) := Id.run do
  let keys := (EightDimerCertificate.partitions degree degree degree).map fun rs ↦
    (rs.filter (fun r ↦ 1 < r)).reverse
  let mut values : Std.HashMap (List ℕ) ℚ := {}
  for key in keys.mergeSort (fun x y ↦ x.sum ≤ y.sum) do
    match key with
    | (k + 2) :: rs =>
      let terms := (wickChildren D b k rs).map fun p ↦ (p.1 : ℚ) * values[wickKey p.2]!
      values := values.insert key (terms.sum / ((b * D + (k + 1 + rs.sum) : ℕ) : ℚ))
    | _ => values := values.insert key 1
  return values.toList.mergeSort fun x y ↦ WickTree.index x.1 ≤ WickTree.index y.1

private def wickExpr : ℕ → List (List ℕ × ℚ) → Expr
  | 0, _ | _, [] => mkApp2 (mkConst ``WickTree.leaf) (toExpr ([] : List ℕ)) (toExpr (1 : ℚ))
  | _ + 1, [(key, value)] =>
    mkApp2 (mkConst ``WickTree.leaf) (toExpr key) (toExpr value)
  | fuel + 1, rows =>
    let m := rows.length / 2
    let (l, r) := rows.splitAt m
    mkApp3 (mkConst ``WickTree.branch) (toExpr (WickTree.index r.head!.1))
      (wickExpr fuel l) (wickExpr fuel r)

elab "wickTree% " d:num b:num degree:num : term => do
  let rows := wickEntries d.getNat b.getNat degree.getNat
  return wickExpr rows.length rows

end PEPSProofs.ReadoutBorn

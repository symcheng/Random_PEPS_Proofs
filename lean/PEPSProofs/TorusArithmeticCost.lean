import PEPSProofs.TorusRowTransfer
import TNLean.MPS.AreaLaw.ViableSet.BoundarySDP.RationalContractionCost

/-! Arithmetic cost of the periodic row algorithm. Complex scalar additions
and multiplications are counted as one operation each. This is within a
fixed constant of the real-arithmetic convention of the manuscript. -/

namespace PEPSProofs.TorusArithmetic

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_vectorOfFnM)
open scoped BigOperators Matrix

/-- Count a scalar operation while evaluating it. -/
noncomputable def scalarOp (op : ℂ → ℂ → ℂ) (a b : ℂ) : Arithmetic ℂ :=
  WriterT.mk (op a b, Multiplicative.ofAdd 1)

/-- Fold a finite family of counted terms from left to right. -/
noncomputable def foldScalar (op : ℂ → ℂ → ℂ) (init : ℂ) :
    (n : ℕ) → (Fin n → Arithmetic ℂ) → Arithmetic ℂ
  | 0, _ => pure init
  | n + 1, entries => do
    let acc ← foldScalar op init n (fun i ↦ entries i.castSucc)
    let term ← entries (Fin.last n)
    scalarOp op acc term

private theorem run_foldScalar (op : ℂ → ℂ → ℂ) (init : ℂ) (n count : ℕ)
    (entries : Fin n → Arithmetic ℂ) (values : Fin n → ℂ)
    (h : ∀ i, (entries i).run = (values i, Multiplicative.ofAdd count)) :
    (foldScalar op init n entries).run =
      ((List.ofFn values).foldl op init, Multiplicative.ofAdd (n * (count + 1))) := by
  induction n with
  | zero => simp [foldScalar, WriterT.run_pure]; rfl
  | succ n ih =>
    simp only [foldScalar, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      ih (fun i ↦ entries i.castSucc) (fun i ↦ values i.castSucc)
        (fun i ↦ h i.castSucc), h, scalarOp, WriterT.run_mk]
    rw [List.ofFn_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    change n * (count + 1) + count + 1 = (n + 1) * (count + 1)
    ring

noncomputable def dot {n : ℕ} (v w : Fin n → ℂ) : Arithmetic ℂ :=
  foldScalar (· + ·) 0 n (fun j ↦ scalarOp (· * ·) (v j) (w j))

theorem run_dot {n : ℕ} (v w : Fin n → ℂ) :
    (dot v w).run = (∑ i, v i * w i, Multiplicative.ofAdd (2 * n)) := by
  have h := run_foldScalar (· + ·) 0 n 1 (fun j ↦ scalarOp (· * ·) (v j) (w j))
    (fun j ↦ v j * w j) (fun _ ↦ rfl)
  simpa [dot, ← List.sum_eq_foldl, Fin.sum_ofFn, Nat.mul_comm] using h

/-- Materialize each matrix entry once so subsequent products can read it
without repeating its arithmetic. -/
noncomputable def storeMatrix {n : ℕ} (entries : Fin n → Fin n → Arithmetic ℂ) :
    Arithmetic (Matrix (Fin n) (Fin n) ℂ) := do
  let rows ← Vector.ofFnM fun i ↦ Vector.ofFnM (entries i)
  pure (Matrix.of fun i j ↦ (rows[i.val])[j.val])

theorem run_storeMatrix {n count : ℕ} (entries : Fin n → Fin n → Arithmetic ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, (entries i j).run = (M i j, Multiplicative.ofAdd count)) :
    (storeMatrix entries).run = (M, Multiplicative.ofAdd (n ^ 2 * count)) := by
  have hrows := run_vectorOfFnM (fun i ↦ Vector.ofFnM (entries i))
    (fun i ↦ Vector.ofFn (M i)) (fun i ↦ run_vectorOfFnM (entries i) (M i) (h i))
  simp only [storeMatrix, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    TNLean.MPS.AreaLaw.RationalContractionCost.run_pure, hrows, Vector.getElem_ofFn]
  exact Prod.ext (by ext i j; rfl) (by
    change n * (n * count) + 0 = n ^ 2 * count
    rw [Nat.add_zero, pow_two, Nat.mul_assoc])

noncomputable def matrixMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Arithmetic (Matrix (Fin n) (Fin n) ℂ) :=
  storeMatrix fun i j ↦ dot (A i) (fun k ↦ B k j)

theorem run_matrixMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (matrixMul A B).run = (A * B, Multiplicative.ofAdd (2 * n ^ 3)) := by
  have h (i j : Fin n) : (dot (A i) (fun k ↦ B k j)).run =
      ((A * B) i j, Multiplicative.ofAdd (2 * n)) := by
    simpa only [Matrix.mul_apply] using run_dot (A i) (fun k ↦ B k j)
  rw [matrixMul, run_storeMatrix _ (A * B) h]
  congr 1
  change n ^ 2 * (2 * n) = 2 * n ^ 3
  ring

noncomputable def matrixWord {n : ℕ} :
    List (Matrix (Fin n) (Fin n) ℂ) → Arithmetic (Matrix (Fin n) (Fin n) ℂ)
  | [] => pure 1
  | A :: As => do
    let B ← matrixWord As
    matrixMul A B

theorem run_matrixWord {n : ℕ} (As : List (Matrix (Fin n) (Fin n) ℂ)) :
    (matrixWord As).run = (As.prod, Multiplicative.ofAdd (2 * As.length * n ^ 3)) := by
  induction As with
  | nil => simp [matrixWord, WriterT.run_pure]; rfl
  | cons A As ih =>
    simp only [matrixWord, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      ih, run_matrixMul, List.prod_cons, List.length_cons]
    congr 1
    change 2 * As.length * n ^ 3 + 2 * n ^ 3 = 2 * (As.length + 1) * n ^ 3
    ring

noncomputable def matrixTrace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Arithmetic ℂ :=
  foldScalar (· + ·) 0 n fun i ↦ pure (M i i)

theorem run_matrixTrace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (matrixTrace M).run = (M.trace, Multiplicative.ofAdd n) := by
  have h := run_foldScalar (· + ·) 0 n 0 (fun i ↦ pure (M i i))
    (fun i ↦ M i i) (fun _ ↦ rfl)
  simpa [matrixTrace, ← List.sum_eq_foldl, Fin.sum_ofFn, Matrix.trace] using h

open TNLean.PEPS (TorusVertex torusBondNetwork)

variable {W H : ℕ} [NeZero W] [NeZero H]
variable {K : Type*} [Fintype K] [DecidableEq K]

private noncomputable def rowTerm (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (r : ZMod H) (input output horizontal : TorusSlice W K) : Arithmetic ℂ :=
  foldScalar (· * ·) 1 W fun i ↦
    let j := ZMod.finEquiv W i
    pure (a (j, r) (output j, horizontal j, input j, horizontal (j - 1)))

omit [NeZero H] [Fintype K] [DecidableEq K] in
private theorem run_rowTerm (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (r : ZMod H) (input output horizontal : TorusSlice W K) :
    (rowTerm a r input output horizontal).run =
      (∏ j : ZMod W, a (j, r) (output j, horizontal j, input j, horizontal (j - 1)),
        Multiplicative.ofAdd W) := by
  let f := fun j : ZMod W ↦ a (j, r) (output j, horizontal j, input j, horizontal (j - 1))
  calc
    _ = ((List.ofFn fun i ↦ f (ZMod.finEquiv W i)).foldl (· * ·) 1,
        Multiplicative.ofAdd (W * (0 + 1))) :=
      run_foldScalar (· * ·) 1 W 0 (fun i ↦ pure (f (ZMod.finEquiv W i))) _ (fun _ ↦ rfl)
    _ = _ := by
      rw [← List.prod_eq_foldl, Fin.prod_ofFn]
      exact Prod.ext ((ZMod.finEquiv W).toEquiv.prod_comp f) (by
        change W * (0 + 1) = W
        simp)

noncomputable def rowEntry (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (r : ZMod H) (input output : TorusSlice W K) : Arithmetic ℂ :=
  foldScalar (· + ·) 0 (Fintype.card (TorusSlice W K)) fun i ↦
    rowTerm a r input output ((Fintype.equivFin (TorusSlice W K)).symm i)

omit [NeZero H] [DecidableEq K] in
theorem run_rowEntry (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (r : ZMod H) (input output : TorusSlice W K) :
    (rowEntry a r input output).run =
      (periodicTorusRowEntry a r input output,
        Multiplicative.ofAdd (Fintype.card (TorusSlice W K) * (W + 1))) := by
  let rterm := fun h : TorusSlice W K ↦ ∏ j : ZMod W, a (j, r) (output j, h j, input j, h (j - 1))
  let e := (Fintype.equivFin (TorusSlice W K)).symm
  rw [rowEntry, run_foldScalar _ _ _ W _ (rterm ∘ e)
    (fun i ↦ run_rowTerm a r input output (e i))]
  rw [← List.sum_eq_foldl, Fin.sum_ofFn]
  exact Prod.ext (e.sum_comp rterm) rfl

/-- Compute each horizontal transfer table once, then multiply the stored tables
and trace their product. Inputs are the entries of the site operators. -/
noncomputable def periodicContraction (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    Arithmetic ℂ := do
  let e := (Fintype.equivFin (TorusSlice W K)).symm
  let rows ← Vector.ofFnM fun r : Fin H ↦
    storeMatrix (fun i j ↦ rowEntry a (ZMod.finEquiv H r) (e i) (e j))
  let product ← matrixWord rows.toList
  matrixTrace product

/-- Correctness and an exact scalar-operation count for the periodic contraction. -/
theorem run_periodicContraction (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    let n := Fintype.card (TorusSlice W K)
    (periodicContraction a).run =
      (torusBondNetwork a 1 1, Multiplicative.ofAdd (H * (W + 3) * n ^ 3 + n)) := by
  let n := Fintype.card (TorusSlice W K)
  let e := (Fintype.equivFin (TorusSlice W K)).symm
  have hrow (r : Fin H) :
      (storeMatrix (fun i j ↦ rowEntry a (ZMod.finEquiv H r) (e i) (e j))).run =
        (periodicTorusRowMatrix a r, Multiplicative.ofAdd (n ^ 2 * (n * (W + 1)))) :=
    run_storeMatrix _ _ (fun i j ↦ run_rowEntry a (ZMod.finEquiv H r) (e i) (e j))
  have hrows := run_vectorOfFnM _ _ hrow
  change (Vector.ofFnM (fun r : Fin H ↦ storeMatrix (fun i j ↦
    rowEntry a (ZMod.finEquiv H r) (e i) (e j))) >>= fun rows ↦
      matrixWord rows.toList >>= matrixTrace).run = _
  rw [TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, hrows]
  simp only [TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, Vector.toList_ofFn,
    run_matrixWord, List.length_ofFn, run_matrixTrace, torusBondNetwork_eq_trace_periodic_rows]
  congr 1
  change H * (n ^ 2 * (n * (W + 1))) + (2 * H * n ^ 3 + n) = H * (W + 3) * n ^ 3 + n
  ring

end PEPSProofs.TorusArithmetic

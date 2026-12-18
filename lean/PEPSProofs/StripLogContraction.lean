import PEPSProofs.TorusArithmeticCost

/-! A removed row separates the cyclic contraction via a rank-one
transfer matrix. The transposed network uses the existing periodic
contraction routine to sweep along a strip's long direction. -/

open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped Matrix BigOperators

namespace PEPSProofs.StripLog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_prod_common_column (u : ι → ℂ) (rows : List (ι → ℂ)) (hn : rows ≠ []) :
    Matrix.trace (rows.map (Matrix.vecMulVec u)).prod = (rows.map (u ⬝ᵥ ·)).prod := by
  induction rows with
  | nil => exact (hn rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy : Matrix.vecMulVec u x * Matrix.vecMulVec u y =
          (u ⬝ᵥ x) • Matrix.vecMulVec u y := by
        rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, dotProduct_comm x u]
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, hxy, smul_mul_assoc, Matrix.trace_smul]
      have hy := ih (by simp : y :: ys ≠ [])
      simp only [List.map_cons, List.prod_cons] at hy
      rw [hy, smul_eq_mul]

/-- The same rank-one cut starts every block. The trace of their product
is the product of the individual block traces. -/
theorem trace_prod_rankOne_blocks (u v : ι → ℂ) (blocks : List (Matrix ι ι ℂ)) (hn : blocks ≠ []) :
    Matrix.trace (blocks.map (fun B ↦ Matrix.vecMulVec u v * B)).prod =
      (blocks.map (fun B ↦ Matrix.trace (Matrix.vecMulVec u v * B))).prod := by
  have hh : blocks.map (v ᵥ* ·) ≠ [] := by
    cases blocks with
    | nil => exact (hn rfl).elim
    | cons x xs => simp
  simpa only [List.map_map, Function.comp_def, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec] using
    trace_prod_common_column u (blocks.map (v ᵥ* ·)) hh

variable {W H : ℕ} [NeZero W] [NeZero H]
variable {K : Type*} [Fintype K]

/-- Exchange the horizontal and vertical legs along with the coordinates. -/
def transposeSiteTensor
    (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    TorusVertex H W → (K × K × K × K) → ℂ :=
  fun v q ↦ a v.swap (q.2.1, q.1, q.2.2.2, q.2.2.1)

theorem torusBondNetwork_transposeSiteTensor
    [DecidableEq K]
    (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    torusBondNetwork a 1 1 = torusBondNetwork (transposeSiteTensor a) 1 1 := by
  let e : TorusVertex W H ≃ TorusVertex H W := Equiv.prodComm _ _
  let f := e.arrowCongr (Equiv.refl K)
  rw [torusBondNetwork_one, torusBondNetwork_one, Finset.sum_comm, ← f.sum_comp]
  refine Finset.sum_congr rfl fun vb _ ↦ ?_
  rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun hb _ ↦ ?_
  rw [← e.prod_comp]
  rfl

/-- Regard the tensors in one horizontal row as a transfer matrix. -/
noncomputable def matrixOfRow (a : ZMod W → (K × K × K × K) → ℂ) :
    Matrix (Fin (Fintype.card (TorusSlice W K))) (Fin (Fintype.card (TorusSlice W K))) ℂ :=
  periodicTorusRowMatrix (H := 1) (fun v ↦ a v.1) 0

/-- Moving the row to a torus of height one leaves its transfer entries
unchanged. Only the later cyclic product uses the height. -/
theorem matrixOfRow_eq_periodicTorusRowMatrix
    (a : TorusVertex W H → (K × K × K × K) → ℂ) (i : Fin H) :
    matrixOfRow (fun x ↦ a (x, ZMod.finEquiv H i)) = periodicTorusRowMatrix a i := by
  rfl

/-- The product tensor from a single weight on each of the four legs. -/
def separatedTensor (d : K → ℂ) (q : K × K × K × K) : ℂ :=
  d q.1 * d q.2.1 * d q.2.2.1 * d q.2.2.2

/-- An entire row of separated tensors gives a rank-one transfer matrix. -/
theorem matrixOfRow_separated (d : K → ℂ) :
    ∃ u v, matrixOfRow (W := W) (fun _ ↦ separatedTensor d) = Matrix.vecMulVec u v := by
  let E := (Fintype.equivFin (TorusSlice W K)).symm
  let boundary (g : TorusSlice W K) := ∏ x, d (g x)
  let edgeWeight (h : TorusSlice W K) := ∏ x, d (h x) * d (h (x - 1))
  let c := ∑ h : TorusSlice W K, edgeWeight h
  refine ⟨fun i ↦ boundary (E i), fun j ↦ c * boundary (E j), ?_⟩
  ext i j
  change (∑ h : TorusSlice W K, ∏ x,
      d (E j x) * d (h x) * d (E i x) * d (h (x - 1))) =
      boundary (E i) * (c * boundary (E j))
  calc
    _ = ∑ h : TorusSlice W K, (boundary (E i) * boundary (E j)) * edgeWeight h := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [boundary, edgeWeight, Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [← Finset.mul_sum]; unfold c; ring

/-- Use an ordered list of rows as the sites on a rectangular torus. -/
def sitesOfRows (rows : List (ZMod W → (K × K × K × K) → ℂ)) [NeZero rows.length] :
    TorusVertex W rows.length → (K × K × K × K) → ℂ :=
  fun v ↦ rows.get ⟨v.2.val, ZMod.val_lt v.2⟩ v.1

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem torusBondNetwork_sitesOfRows [DecidableEq K]
    (rows : List (ZMod W → (K × K × K × K) → ℂ)) [NeZero rows.length] :
    torusBondNetwork (sitesOfRows rows) 1 1 = Matrix.trace (rows.map matrixOfRow).prod := by
  rw [torusBondNetwork_eq_trace_periodic_rows]
  have h : List.ofFn (periodicTorusRowMatrix (sitesOfRows rows)) =
      List.ofFn (fun i : Fin rows.length ↦ matrixOfRow (rows.get i)) := by
    congr 1
    funext i
    rw [← matrixOfRow_eq_periodicTorusRowMatrix]
    apply congrArg matrixOfRow
    funext x q
    exact congrArg (fun j ↦ rows.get j x q) (Fin.ext (finEquiv_val i))
  rw [h]
  change Matrix.trace (List.ofFn (matrixOfRow ∘ rows.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- When the first row of each block is a separated row, the trace can
be computed from the blocks independently. -/
theorem trace_rows_of_separated_blocks (d : K → ℂ)
    (strips : List (List (ZMod W → (K × K × K × K) → ℂ))) (hn : strips ≠ []) :
    let addCut := fun rows ↦ (fun _ : ZMod W ↦ separatedTensor d) :: rows
    Matrix.trace (((strips.flatMap addCut).map matrixOfRow).prod) =
      (strips.map fun rows ↦ Matrix.trace (((addCut rows).map matrixOfRow).prod)).prod := by
  intro addCut
  let R := matrixOfRow (W := W) (fun _ ↦ separatedTensor d)
  let M := fun rows : List (ZMod W → (K × K × K × K) → ℂ) ↦ (rows.map matrixOfRow).prod
  have hProd (xs : List (List (ZMod W → (K × K × K × K) → ℂ))) :
      ((xs.flatMap addCut).map matrixOfRow).prod = (xs.map fun rows ↦ R * M rows).prod := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
      rfl
  obtain ⟨u, v, hR⟩ := matrixOfRow_separated (W := W) d
  rw [hProd strips]
  have hm : strips.map M ≠ [] := by
    intro h
    apply hn
    cases strips <;> simp_all
  change Matrix.trace (strips.map fun rows ↦ R * M rows).prod =
    (strips.map fun rows ↦ Matrix.trace (R * M rows)).prod
  have hRu : R = Matrix.vecMulVec u v := hR
  rw [hRu]
  simpa only [List.map_map, Function.comp_def] using trace_prod_rankOne_blocks u v (strips.map M) hm

private def addSeparator (d : K → ℂ) (rows : List (ZMod W → (K × K × K × K) → ℂ)) :=
  (fun _ ↦ separatedTensor d) :: rows

omit [NeZero W] [Fintype K] in
private theorem addSeparator_length_pos (d : K → ℂ) (rows : List (ZMod W → (K × K × K × K) → ℂ)) :
    0 < (addSeparator d rows).length := Nat.succ_pos _

variable [DecidableEq K]

/-- The finite torus representing one cut strip contains a single separated
row followed by the retained rows. -/
noncomputable def stripNetwork (d : K → ℂ) (rows : List (ZMod W → (K × K × K × K) → ℂ)) : ℂ :=
  letI : NeZero (addSeparator d rows).length := ⟨(addSeparator_length_pos d rows).ne'⟩
  torusBondNetwork (sitesOfRows (addSeparator d rows)) 1 1

/-- Sweep one strip in the direction whose boundary uses only its short width. -/
noncomputable def evaluateStrip (d : K → ℂ) (rows : List (ZMod W → (K × K × K × K) → ℂ)) : Arithmetic ℂ :=
  letI : NeZero (addSeparator d rows).length := ⟨(addSeparator_length_pos d rows).ne'⟩
  TorusArithmetic.periodicContraction (transposeSiteTensor (sitesOfRows (addSeparator d rows)))

def stripCount (long short alphabet : ℕ) : ℕ :=
  long * (short + 3) * (alphabet ^ short) ^ 3 + alphabet ^ short

/-- Exact value and arithmetic count for one strip, including the separated row. -/
theorem run_evaluateStrip (d : K → ℂ) (rows : List (ZMod W → (K × K × K × K) → ℂ)) :
    (evaluateStrip d rows).run =
      (stripNetwork d rows, Multiplicative.ofAdd (stripCount W (rows.length + 1) (Fintype.card K))) := by
  let _ : NeZero (addSeparator d rows).length := ⟨(addSeparator_length_pos d rows).ne'⟩
  have hCard : Fintype.card (TorusSlice (addSeparator d rows).length K) =
      Fintype.card K ^ (rows.length + 1) := by
    change Fintype.card (ZMod (addSeparator d rows).length → K) = _
    rw [Fintype.card_fun, ZMod.card]
    rfl
  rw [evaluateStrip, TorusArithmetic.run_periodicContraction, ← torusBondNetwork_transposeSiteTensor,
    stripNetwork, hCard]
  rfl

noncomputable def evaluateSeparatedStrips (d : K → ℂ) :
    List (List (ZMod W → (K × K × K × K) → ℂ)) → Arithmetic ℂ
  | [] => pure 1
  | rows :: rest => do
    let v ← evaluateStrip d rows
    let w ← evaluateSeparatedStrips d rest
    TorusArithmetic.scalarOp (· * ·) v w

theorem run_evaluateSeparatedStrips (d : K → ℂ) (strips : List (List (ZMod W → (K × K × K × K) → ℂ))) :
    (evaluateSeparatedStrips d strips).run =
      ((strips.map (stripNetwork d)).prod,
        Multiplicative.ofAdd (strips.map (fun rows ↦ stripCount W (rows.length + 1) (Fintype.card K) + 1)).sum) := by
  induction strips with
  | nil => rfl
  | cons rows rest ih =>
    simp only [evaluateSeparatedStrips, run_bind, run_evaluateStrip, ih, TorusArithmetic.scalarOp, WriterT.run_mk,
      List.map_cons, List.prod_cons, List.sum_cons]
    congr 1
    let a := stripCount W (rows.length + 1) (Fintype.card K)
    let b := (rest.map (fun rows ↦ stripCount W (rows.length + 1) (Fintype.card K) + 1)).sum
    change a + (b + 1) = (a + 1) + b
    omega

omit [NeZero W] [Fintype K] [DecidableEq K] in
private theorem separatedStrips_length_pos (d : K → ℂ)
    (strips : List (List (ZMod W → (K × K × K × K) → ℂ))) (hn : strips ≠ []) :
    0 < (strips.flatMap (addSeparator d)).length := by
  cases strips with
  | nil => exact (hn rfl).elim
  | cons r rs => simp [addSeparator]

/-- The independent strip sweep agrees with the original uncut
rectangular network containing the designated separated rows. -/
theorem evaluateSeparatedStrips_eq_torusBondNetwork
    (d : K → ℂ) (strips : List (List (ZMod W → (K × K × K × K) → ℂ))) (hn : strips ≠ []) :
    let _ : NeZero (strips.flatMap (addSeparator d)).length := ⟨(separatedStrips_length_pos d strips hn).ne'⟩
    (evaluateSeparatedStrips d strips).run.1 = torusBondNetwork (sitesOfRows (strips.flatMap (addSeparator d))) 1 1 := by
  let _ : NeZero (strips.flatMap (addSeparator d)).length := ⟨(separatedStrips_length_pos d strips hn).ne'⟩
  change (evaluateSeparatedStrips d strips).run.1 = torusBondNetwork (sitesOfRows (strips.flatMap (addSeparator d))) 1 1
  calc
    _ = (strips.map (stripNetwork d)).prod := by rw [run_evaluateSeparatedStrips]
    _ = Matrix.trace (((strips.flatMap (addSeparator d)).map matrixOfRow).prod) := by
      rw [show Matrix.trace (((strips.flatMap (addSeparator d)).map matrixOfRow).prod) = _
        from trace_rows_of_separated_blocks d strips hn]
      congr 1
      apply List.map_congr_left
      intro r _
      rw [stripNetwork, torusBondNetwork_sitesOfRows]
      rfl
    _ = _ := (torusBondNetwork_sitesOfRows _).symm

end PEPSProofs.StripLog

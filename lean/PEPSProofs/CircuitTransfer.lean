import PEPSProofs.ArithmeticCircuit

/-! Circuit cost of the periodic sweep used in the proof of `thm:A`.
Each step stores its entire matrix product so that all entries can be read
again in the next multiplication. -/

open TNLean.PEPS (TorusVertex torusBondNetwork)
open scoped Matrix BigOperators

namespace PEPSProofs.Circuit

variable {Ω : Type} {Γ : Set (Wire Ω)} {n c : ℕ}

private def matrixWires (M : Ω → Matrix (Fin n) (Fin n) ℂ) : Set (Wire Ω) :=
  Set.range (fun ij : Fin n × Fin n ↦ fun x ↦ M x ij.1 ij.2)

private theorem matrixEntries (M : Ω → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, Cost Γ c (fun x ↦ M x i j)) :
    Builds Γ (n ^ 2 * c) (matrixWires M) := by
  simpa only [matrixWires, Fintype.card_prod, Fintype.card_fin, pow_two] using
    family (fun ij : Fin n × Fin n ↦ fun x ↦ M x ij.1 ij.2) (fun ij ↦ h ij.1 ij.2)

/-- Both factors are stored in full before any dot product reads them. -/
private theorem matrixMul {d : ℕ} (A B : Ω → Matrix (Fin n) (Fin n) ℂ)
    (hA : Builds Γ c (matrixWires A)) (hB : Builds Γ d (matrixWires B)) :
    Builds Γ (c + d + 2 * n ^ 3) (matrixWires fun x ↦ A x * B x) := by
  refine (hA.both hB).seq ?_
  rw [show 2 * n ^ 3 = n ^ 2 * (n * (1 + 1)) by ring]
  apply matrixEntries
  intro i j
  let Δ := Γ ∪ (matrixWires A ∪ matrixWires B)
  have term (k : Fin n) : Cost Δ 1 (fun x ↦ A x i k * B x k j) := by
    have left : Cost Δ 0 (fun x ↦ A x i k) := wire (Or.inr (Or.inl ⟨(i, k), rfl⟩))
    have right : Cost Δ 0 (fun x ↦ B x k j) := wire (Or.inr (Or.inr ⟨(k, j), rfl⟩))
    exact left.mul right
  simpa only [Matrix.mul_apply, Fintype.card_fin] using
    sum (fun k : Fin n ↦ fun x ↦ A x i k * B x k j) term

/-- Multiply in list order. The empty word is the constant identity matrix. -/
private theorem matrixWord {r : ℕ} (M : Ω → Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, Builds Γ c (matrixWires fun x ↦ M x i)) :
    Builds Γ (r * (c + 2 * n ^ 3)) (matrixWires fun x ↦ (List.ofFn (M x)).prod) := by
  induction r with
  | zero =>
    have h := matrixEntries (Γ := Γ) (c := 0) (fun _ : Ω ↦ (1 : Matrix (Fin n) (Fin n) ℂ))
      (fun i j ↦ Builds.const ((1 : Matrix (Fin n) (Fin n) ℂ) i j))
    simpa only [List.ofFn_zero, List.prod_nil, Nat.mul_zero, Nat.zero_mul] using h
  | succ r ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [show (r + 1) * (c + 2 * n ^ 3) = c + r * (c + 2 * n ^ 3) + 2 * n ^ 3 by ring]
    exact matrixMul _ _ (hM 0) (ih (fun x i ↦ M x i.succ) (fun i ↦ hM i.succ))

private theorem matrixTrace (M : Ω → Matrix (Fin n) (Fin n) ℂ)
    (hM : Builds Γ c (matrixWires M)) : Cost Γ (c + n) (fun x ↦ (M x).trace) := by
  refine hM.seq ?_
  have diag (i : Fin n) : Cost (Γ ∪ matrixWires M) 0 (fun x ↦ M x i i) :=
    wire (Or.inr ⟨(i, i), rfl⟩)
  simpa only [Matrix.trace, Matrix.diag_apply, Fintype.card_fin, Nat.zero_add, Nat.mul_one] using
    sum (fun i : Fin n ↦ fun x ↦ M x i i) diag

variable {W H : ℕ} [NeZero W] [NeZero H] {K : Type} [Fintype K] [DecidableEq K]

omit [NeZero H] [DecidableEq K] in
private theorem rowEntry (a : Ω → TorusVertex W H → (K × K × K × K) → ℂ)
    (ha : ∀ v q, Cost Γ 0 (fun x ↦ a x v q)) (r : ZMod H) (u v : TorusSlice W K) :
    Cost Γ (Fintype.card (TorusSlice W K) * (W + 1))
      (fun x ↦ periodicTorusRowEntry (a x) r u v) := by
  let term := fun (h : TorusSlice W K) (j : ZMod W) (x : Ω) ↦
    a x (j, r) (v j, h j, u j, h (j - 1))
  refine sum (fun h : TorusSlice W K ↦ fun x ↦ ∏ j : ZMod W, term h j x) ?_
  intro h
  simpa only [ZMod.card, Nat.zero_add, Nat.mul_one] using
    prod (term h) (fun j ↦ ha (j, r) (v j, h j, u j, h (j - 1)))

/-- Periodic contraction from available site entries. Each of the `H` rows
costs `(W + 1) * n ^ 3` to form and `2 * n ^ 3` to multiply into the product.
The final diagonal sum costs `n` more operations. -/
theorem periodic (a : Ω → TorusVertex W H → (K × K × K × K) → ℂ)
    (ha : ∀ v q, Cost Γ 0 (fun x ↦ a x v q)) :
    let n := Fintype.card (TorusSlice W K)
    Cost Γ (H * (W + 3) * n ^ 3 + n) (fun x ↦ torusBondNetwork (a x) 1 1) := by
  let n := Fintype.card (TorusSlice W K)
  let e := (Fintype.equivFin (TorusSlice W K)).symm
  let M := fun x ↦ periodicTorusRowMatrix (a x)
  have hrow (r : Fin H) : Builds Γ (n ^ 2 * (n * (W + 1))) (matrixWires fun x ↦ M x r) :=
    matrixEntries _ (fun i j ↦ rowEntry a ha (ZMod.finEquiv H r) (e i) (e j))
  have h := matrixTrace _ (matrixWord M hrow)
  rw [show H * (n ^ 2 * (n * (W + 1)) + 2 * n ^ 3) = H * (W + 3) * n ^ 3 by ring] at h
  simpa only [torusBondNetwork_eq_trace_periodic_rows] using h

end PEPSProofs.Circuit

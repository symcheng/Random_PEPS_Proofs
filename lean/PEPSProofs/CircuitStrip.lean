import PEPSProofs.CircuitActivity
import PEPSProofs.CircuitCertificate
import PEPSProofs.StripLogTheorem

/-! Circuit accounting for the logarithmic strip estimator in `thm:striplog`. -/

open TNLean.PEPS (TorusVertex torusBondNetwork)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)

namespace PEPSProofs.Circuit

open StripLog
open TorusArithmetic (run_materializeActivityOperators run_realPower)

/-- The arithmetic circuit computes the argument of the logarithm. The final
five operations are two logarithms, one product, one division and one
subtraction. The correction coefficient is fixed before seeing the input. -/
def LogEval {Ω : Type} (Γ : Set (Wire Ω)) (E : Ω → Arithmetic ℝ) (c : ℕ) : Prop :=
  ∃ (k : ℕ) (g : Ω → ℝ), (∀ x, (E x).run.2.toAdd = k + 5) ∧ RealCost Γ k g ∧
    ∀ x, (E x).run.1 = Real.log (g x) - (c : ℝ) * Real.log 2 / 2

variable {Ω : Type} {Γ : Set (Wire Ω)} {L : ℕ} [NeZero L]
variable {K : Type} [Fintype K] [DecidableEq K]

/-- The short direction is fixed by the labels of the retained rows. The
extra row is a constant, so transposing the strip needs no input gates. -/
private theorem strip (a : Ω → TorusVertex L L → (K × K × K × K) → ℂ)
    (ha : ∀ v q, Cost Γ 0 (fun x ↦ a x v q)) (d : K → ℂ) (r : List (Fin L)) :
    Cost Γ (stripCount L (r.length + 1) (Fintype.card K))
      (fun x ↦ stripNetwork d (r.map fun i j ↦ a x (j, ZMod.finEquiv L i))) := by
  let idx := none :: r.map some
  let _ : NeZero idx.length := ⟨(Nat.succ_pos _).ne'⟩
  let row (x : Ω) (i : Option (Fin L)) (j : ZMod L) :=
    match i with
    | none => separatedTensor d
    | some k => a x (j, ZMod.finEquiv L k)
  let t (x : Ω) (v : TorusVertex L idx.length) :=
    row x (idx.get ((ZMod.finEquiv idx.length).symm v.2)) v.1
  have entry (i : Option (Fin L)) (j : ZMod L) (q : K × K × K × K) :
      Cost Γ 0 (fun x ↦ row x i j q) := by
    cases i with
    | none => exact Builds.const (separatedTensor d q)
    | some k => exact ha (j, ZMod.finEquiv L k) q
  have sweep := periodic (Γ := Γ) (fun x ↦ transposeSiteTensor (t x))
    (fun v q ↦ entry (idx.get ((ZMod.finEquiv idx.length).symm v.1)) v.2
      (q.2.1, q.1, q.2.2.2, q.2.2.1))
  have value (x : Ω) : torusBondNetwork (transposeSiteTensor (t x)) 1 1 =
      stripNetwork d (r.map fun i j ↦ a x (j, ZMod.finEquiv L i)) := by
    rw [← torusBondNetwork_transposeSiteTensor, torusBondNetwork_eq_trace_periodic_rows,
      stripNetwork, torusBondNetwork_sitesOfRows]
    have hrow : periodicTorusRowMatrix (t x) = (matrixOfRow ∘ row x) ∘ idx.get := by
      funext i
      rw [← matrixOfRow_eq_periodicTorusRowMatrix]
      change matrixOfRow (row x (idx.get ((ZMod.finEquiv idx.length).symm
        (ZMod.finEquiv idx.length i)))) = matrixOfRow (row x (idx.get i))
      rw [(ZMod.finEquiv idx.length).symm_apply_apply]
    rw [hrow, ← List.map_ofFn, List.ofFn_get]
    change Matrix.trace (idx.map (matrixOfRow ∘ row x)).prod =
      Matrix.trace (((fun _ : ZMod L ↦ separatedTensor d) ::
        r.map (fun i j ↦ a x (j, ZMod.finEquiv L i))).map matrixOfRow).prod
    simp only [idx, List.map_cons, List.map_map, Function.comp_def]
    rfl
  simpa only [value, TorusSlice, Fintype.card_fun, ZMod.card, idx, List.length_cons,
    List.length_map, stripCount] using sweep

/-- Each band uses the stored entries of its tail, then contributes one
multiplication to the product of independently contracted strips. -/
private theorem strips (a : Ω → TorusVertex L L → (K × K × K × K) → ℂ)
    (ha : ∀ v q, Cost Γ 0 (fun x ↦ a x v q)) (d : K → ℂ) (bs : List (List (Fin L))) :
    Cost Γ (bs.map (fun b ↦ stripCount L (b.tail.length + 1) (Fintype.card K) + 1)).sum
      (fun x ↦ (bs.map fun b ↦
        stripNetwork d (b.tail.map fun i j ↦ a x (j, ZMod.finEquiv L i))).prod) := by
  induction bs with
  | nil => exact Builds.const 1
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ((strip a ha d b.tail).mul ih).bound (by omega)

variable [Fact (1 < L)] [Fact (2 < L)]

/-- The exact counter of the strip estimator pays for a single shared
Gram table, the strip contractions, scaling and the logarithmic correction. -/
theorem stripLogEval :
    LogEval rows (evaluateLogNorm (L := L)) (separatorSites L (logarithmicWidth L)).card := by
  let N := L * L
  let b := logarithmicWidth L
  let S := separatorSites L b
  let U := Finset.univ \ S
  let K := Fin 2 × Fin 2
  let a (A : SquareTorusRows L 2 2) := torusPairedOperator (activityOperators A U)
  let z (A : SquareTorusRows L 2 2) :=
    ((tailSiteRows (a A) b).map (stripNetwork diagonalLeg)).prod
  let c := ((bands L b).map (fun r ↦ stripCount L (r.tail.length + 1) 4 + 1)).sum
  refine ⟨2048 * N + c + N + 1, fun A ↦ (2 : ℝ) ^ N * (z A).re, ?_, ?_, ?_⟩
  · intro A
    simp only [evaluateLogNorm, run_bind, run_materializeActivityOperators,
      run_evaluateSeparatedStrips, run_realPower, WriterT.run_mk, Fintype.card_prod,
      Fintype.card_fin, tailSiteRows, List.map_map, Function.comp_def, List.length_map]
    change N * 2 ^ 8 * (3 * 2 + 2) + (c + (N + 6)) = 2048 * N + c + N + 1 + 5
    ring
  · let entries (q : TorusVertex L L × K × K × K × K) : Wire (SquareTorusRows L 2 2) :=
      fun A ↦ a A q.1 q.2
    have table := family (Γ := rows) (n := 3 * 2 + 2) entries (by
      intro q
      dsimp only [entries, a, torusPairedOperator, torusPairedSite]
      exact activityEntry (fun A : SquareTorusRows L 2 2 ↦ A) input U q.1 _ _)
    have sweep : Cost (rows ∪ Set.range entries) c z := by
      have h := strips (Γ := rows ∪ Set.range entries) (K := K) a
        (fun v q ↦ wire (Or.inr ⟨(v, q), rfl⟩)) diagonalLeg (bands L b)
      simpa only [c, z, tailSiteRows, List.map_map, Function.comp_def, K,
        Fintype.card_prod, Fintype.card_fin] using h
    have scale : RealCost rows N (fun _ : SquareTorusRows L 2 2 ↦ (2 : ℝ) ^ N) :=
      (Builds.const _).bound (Nat.zero_le _)
    refine (real_mul (b := fun A ↦ (z A).re) scale (table.seq sweep).re).bound (le_of_eq ?_)
    simp only [TorusVertex, K, N, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  · intro A
    simp only [evaluateLogNorm, run_bind, run_materializeActivityOperators,
      run_evaluateSeparatedStrips, run_realPower, WriterT.run_mk]
    rfl

end PEPSProofs.Circuit

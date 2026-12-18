import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysRows

/-! Assemble checked packed transitions into exact D=6 integer rows. -/

namespace PEPSProofs.ReadoutBorn

/-- The table indexed by suffix size realizes both exact convolutions if its
seed and all subsequent bounded transition checks are verified. -/
theorem wickEightJucysPackedTable_correct (table : ℕ → WickJucysPackedPairTable)
    (w₁ w₂ : WickEightSpin → ℕ)
    (hbase : ∀ s : WickEightSpin, wickEightJucysPackedRead (table 1) (wickEightPermCode s) = (w₁ s, w₂ s))
    (hstep : ∀ n, 0 < n → n ≤ 7 → ∀ b : Fin 64,
      wickEightJucysPackedCheckBatch (wickEightJucysPackedTransitionCheck (table n) (table (n + 1)) n) b.val = true)
    (n : ℕ) (hn : 0 < n) (hfit : n ≤ 8) (s : WickEightSpin) :
    wickEightJucysPackedRead (table n) (wickEightPermCode s) =
      (wickJucysConvolution (wickEightJucysSuffix n hfit) 6 w₁ s,
        wickJucysConvolution (wickEightJucysSuffix n hfit) 36 w₂ s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simpa only [wickJucysConvolution_one] using hbase s
    · have hp : 0 < n := by omega
      have hle : n ≤ 7 := by omega
      exact wickEightJucysPackedTransition_correct (table n) (table (n + 1)) n hp hle w₁ w₂ s
        (ih hp (by omega)) (wickEightJucysPackedCheckBatch_code _ (hstep n hp hle) s)

private theorem suffix_eight_eq_refl :
    wickEightJucysSuffix 8 le_rfl = Function.Embedding.refl (Fin 8) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change 0 + i.val = i.val
  exact Nat.zero_add _

/-- The initial pair of integer weights for the two D=6 row inequalities. -/
def wickEightJucysPackedSeed (u : WickEightSpin → ℕ) (s : WickEightSpin) : ℕ × ℕ :=
  if s ∈ wickEightSpinStates then
    (2 ^ (7 - wickSpinLength s) * u s ^ 3, 2 ^ (7 - wickSpinLength s) * u s ^ 2)
  else (0,0)

set_option maxRecDepth 4000 in
/-- Both final packed table entries are precisely the manuscript's integer row numerators. -/
theorem wickEightJucysPackedRows_correct (table : ℕ → WickJucysPackedPairTable)
    (u : WickEightSpin → ℕ)
    (hbase : ∀ s : WickEightSpin,
      wickEightJucysPackedRead (table 1) (wickEightPermCode s) = wickEightJucysPackedSeed u s)
    (hstep : ∀ n, 0 < n → n ≤ 7 → ∀ b : Fin 64,
      wickEightJucysPackedCheckBatch (wickEightJucysPackedTransitionCheck (table n) (table (n + 1)) n) b.val = true)
    (s : WickEightSpin) :
    wickEightJucysPackedRead (table 8) (wickEightPermCode s) =
      (wickEightSixRowNumerator u 1 s, wickEightSixRowNumerator u 2 s) := by
  let seed := fun i : ℕ ↦ fun t : WickEightSpin ↦
    if t ∈ wickEightSpinStates then 2 ^ (7 - wickSpinLength t) * u t ^ (4 - i) else 0
  have hs (t : WickEightSpin) : wickEightJucysPackedSeed u t = (seed 1 t, seed 2 t) := by
    unfold wickEightJucysPackedSeed seed
    split <;> simp_all
  have hb (t : WickEightSpin) := (hbase t).trans (hs t)
  have hh := wickEightJucysPackedTable_correct table (seed 1) (seed 2) hb hstep 8 (by decide) le_rfl s
  rw [suffix_eight_eq_refl] at hh
  have h₁ : wickJucysConvolution (Function.Embedding.refl (Fin 8)) 6 (seed 1) s =
      wickEightSixRowNumerator u 1 s := wickJucysConvolution_eq_rowNumerator u 1 s
  have h₂ : wickJucysConvolution (Function.Embedding.refl (Fin 8)) 36 (seed 2) s =
      wickEightSixRowNumerator u 2 s := wickJucysConvolution_eq_rowNumerator u 2 s
  rw [h₁, h₂] at hh
  exact hh

end PEPSProofs.ReadoutBorn

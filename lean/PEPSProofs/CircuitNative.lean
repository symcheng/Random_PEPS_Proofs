import PEPSProofs.TorusSmall
import PEPSProofs.CircuitNorm

/-! Circuit certificate for the labelled square torus in `thm:A`.
The exact sweep keeps both bond labels, even for self-bonds and parallel bonds. -/

namespace PEPSProofs

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

variable {L D p : ℕ} [NeZero L]

noncomputable def nativePrefixArithmetic (A : NativeTorusRows L D p) {r : ℕ} (hr : 0 < r) : Arithmetic ℝ :=
  if h : 2 < L then
    let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨h⟩
    torusPrefixArithmetic (nativeRowsToSquare A) hr
  else do
    let z ← nativeTorusNorm A
    pure z.re

end PEPSProofs

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex)
open TNLean.MPS.AreaLaw.RationalContractionCost (run_bind run_pure)

variable {L D p : ℕ}

/-- Only individual entries of the supplied labelled tensors are available for free. -/
def nativeRows : Set (Wire (NativeTorusRows L D p)) :=
  {f | ∃ v s i, f = fun A ↦ A v s i}

private theorem nativeInput (v s i) :
    Cost (nativeRows (L := L) (D := D) (p := p)) 0 (fun A ↦ A v s i) := by
  exact wire ⟨v, s, i, rfl⟩

private theorem nativeGram (v : TorusVertex L L) (q : TorusLegs (Fin D × Fin D)) :
    Cost nativeRows (3 * p) (fun A : NativeTorusRows L D p ↦ nativeTorusGram A v q) := by
  have entry (i j : TorusLegs (Fin D)) :
      Cost nativeRows (3 * p) (fun A : NativeTorusRows L D p ↦
        ∑ s, A v s i * star (A v s j)) := by
    have h := sum (Γ := nativeRows) (n := 2)
      (fun (s : Fin p) (A : NativeTorusRows L D p) ↦ A v s i * star (A v s j))
      (fun s ↦ Builds.mul (nativeInput v s i) (Builds.conj (nativeInput v s j)))
    rw [Fintype.card_fin, Nat.mul_comm p] at h
    exact h
  exact entry _ _

variable [NeZero L]

/-- Compute the unnormalized Gram table once and reuse it throughout the sweep. -/
private theorem nativeSweep :
    RealCost nativeRows ((L * L) * D ^ 8 * (3 * p) +
      L * (L + 3) * ((D * D) ^ L) ^ 3 + (D * D) ^ L)
      (nativeTorusSquaredNorm (L := L) (D := D) (p := p)) := by
  let K := Fin D × Fin D
  let entries (q : TorusVertex L L × TorusLegs K) : Wire (NativeTorusRows L D p) :=
    fun A ↦ nativeTorusGram A q.1 q.2
  have table := family (Γ := nativeRows) (n := 3 * p) entries (fun q ↦ nativeGram q.1 q.2)
  have sweep := periodic (Γ := nativeRows ∪ Set.range entries) (K := K) nativeTorusGram
    (fun v q ↦ wire (Or.inr ⟨(v, q), rfl⟩))
  simp only [RealCost, nativeTorusSquaredNorm_eq_gram]
  refine (table.seq sweep).bound (le_of_eq ?_)
  simp only [TorusVertex, TorusLegs, TorusSlice, K, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  ring

/-- For every positive period, the reported counter pays for a fixed circuit
on the original labelled tensor entries at the prescribed radius. -/
theorem nativePrefix (hD : D ≠ 0) {r : ℕ} (hr : 0 < r) :
    RealEval (nativeRows (L := L) (D := D) (p := p)) (fun A ↦ nativePrefixArithmetic A hr) := by
  by_cases hL : 2 < L
  · let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨hL⟩
    simp only [nativePrefixArithmetic, dite_eq_left hL]
    exact prefixCircuit (fun A ↦ nativeRowsToSquare A)
      (fun v s i ↦ nativeInput v s (nativeTorusSiteIndexEquiv v i)) hD hr
  · simp only [RealEval, nativePrefixArithmetic, dite_eq_right hL, run_bind,
      run_nativeTorusNorm, run_pure, Complex.ofReal_re]
    exact ⟨_, fun _ ↦ rfl, nativeSweep⟩

end PEPSProofs.Circuit

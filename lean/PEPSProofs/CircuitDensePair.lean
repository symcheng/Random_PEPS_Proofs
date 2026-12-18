import PEPSProofs.CircuitNorm
import PEPSProofs.CircuitPair
import PEPSProofs.DenseBathNormApproximation

/-! Joint arithmetic cost for the fixed-profile estimator in
`ext:thm:densebath` (ii). The profile and the radius are fixed before
the tensor draw. No decay assumption is needed for the cost certificate. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (torusGraph)
open FrontierFive (Cut)
open ReadoutBorn

/-- Keep the numerator as the first output and reuse it for the division. -/
private theorem keepNumerator {Ω : Type} {Γ : Set (Wire Ω)} {k l : ℕ}
    {a b : Ω → ℝ} (ha : RealCost Γ k a) (hb : RealCost Γ l b) :
    Builds Γ (k + l + 1) {fun x ↦ (a x : ℂ), fun x ↦ ((a x / b x : ℝ) : ℂ)} := by
  let Δ := Γ ∪ {fun x ↦ (a x : ℂ)}
  have read : RealCost Δ 0 a := wire (Or.inr rfl)
  have den : RealCost Δ l b := hb.inputs Set.subset_union_left
  simpa only [Set.singleton_union, Nat.zero_add, Nat.add_assoc] using
    ha.seq (read.both (real_div read den))

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- One circuit pays for the projected rows, both prefix sweeps and the
final division. Its two outputs are the projected weight and its probability. -/
theorem densePair (hD : D ≠ 0) (c : Cut (torusGraph L L))
    (φ : c.removed → Fin p → ℂ) {r : ℕ} (hr : 0 < r) :
    PairEval (rows (D := D)) (fun A ↦ denseBathNormApproxArithmetic c A φ hr) := by
  obtain ⟨k, hk, hnum⟩ := prefixCircuit (D := D)
    (fun A ↦ c.projectedSiteRows A φ) (projected c φ) hD hr
  obtain ⟨l, hl, hden⟩ := prefixCircuit (L := L) (p := p) id input hD hr
  refine ⟨c.removed.card * D ^ 4 * (3 * p) + k + l + 1, ?_, ?_⟩
  · intro A
    rw [run_denseBathNormApproxArithmetic _ _ _ hD, ← hk A, ← hl A]
    simp only [run_torusPrefixArithmetic _ hD, toAdd_ofAdd, denseBathNormApproxCount,
      two_mul, Nat.add_assoc]
  · simp only [run_torusPrefixArithmetic _ hD] at hnum hden
    simp only [run_denseBathNormApproxArithmetic _ _ _ hD]
    exact keepNumerator ((prepare (D := D) c.removed φ).seq hnum) hden

end PEPSProofs.Circuit

import PEPSProofs.CircuitCertificate
import PEPSProofs.CircuitProjector

/-! Simultaneous evaluation of the Born probability and projected norm.
The already computed probability is a shared wire, charged only once. -/

open TNLean.PEPS (TorusVertex)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs.Circuit

open FrontierFive

variable {Ω : Type} {Γ : Set (Wire Ω)}

/-- Compute `q` and `z` once, keep `q`, then form `q * z`. -/
theorem paired {Q Z : Ω → Arithmetic ℝ} (hq : RealEval Γ Q) (hz : RealEval Γ Z)
    (E : Ω → Arithmetic (ℝ × ℝ))
    (hrun : ∀ x, (E x).run =
      (((Q x).run.1, (Q x).run.1 * (Z x).run.1),
       Multiplicative.ofAdd ((Q x).run.2.toAdd + (Z x).run.2.toAdd + 1))) :
    PairEval Γ E := by
  obtain ⟨k, hk, hq⟩ := hq
  obtain ⟨l, hl, hz⟩ := hz
  refine ⟨k + l + 1, ?_, ?_⟩
  · intro x
    rw [hrun, hk, hl]
    rfl
  · let q := fun x ↦ (Q x).run.1
    let z := fun x ↦ (Z x).run.1
    let Δ := Γ ∪ ({fun x ↦ (q x : ℂ)} ∪ {fun x ↦ (z x : ℂ)})
    have hq' : RealCost Δ 0 q := wire (Or.inr (Or.inl rfl))
    have hz' : RealCost Δ 0 z := wire (Or.inr (Or.inr rfl))
    have h := (hq.both hz).seq (hq'.both (real_mul hq' hz'))
    simp only [hrun]
    rw [← Set.singleton_union]
    exact h

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

theorem projectorEval (hD : D ≠ 0) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (r : ℕ) :
    RealEval (rows (D := D)) (torusProjectorEstimateAtRadius X φ r) := by
  refine ⟨_, ?_, projector hD X φ r⟩
  intro T
  rw [torusProjectorEstimateAtRadius_exact_cost hD]
  rfl

end PEPSProofs.Circuit

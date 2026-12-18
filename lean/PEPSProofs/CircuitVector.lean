import PEPSProofs.CircuitCertificate
import PEPSProofs.SequentialLogWeights

/-! Simultaneous circuits for one entire conditional probability vector.
The sum used for normalization is computed once and can be shared. -/

namespace PEPSProofs.Circuit

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open SequentialSampling (normalizedMass)

variable {Ω : Type} {p : ℕ} {Γ : Set (Wire Ω)} {E : Ω → Arithmetic (Vector ℝ p)}

/-- All coordinates of the returned vector share one budget. -/
def VectorEval (Γ : Set (Wire Ω)) (E : Ω → Arithmetic (Vector ℝ p)) : Prop :=
  ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧
    Builds Γ k (Set.range (fun a : Fin p ↦ fun x ↦ ((E x).run.1[a.val] : ℂ)))

theorem VectorEval.of_run (W : Ω → Fin p → ℝ) (k : ℕ)
    (hrun : ∀ x, (E x).run = (Vector.ofFn (W x), Multiplicative.ofAdd k))
    (hbuild : Builds Γ k (Set.range (fun a : Fin p ↦ fun x ↦ (W x a : ℂ)))) :
    VectorEval Γ E := by
  refine ⟨k, ?_, ?_⟩
  · intro x
    rw [hrun]
    rfl
  · simpa only [hrun, Vector.getElem_ofFn] using hbuild

/-- Compute each candidate, accumulate their shared total, then divide. -/
theorem normalizedEval (W : Ω → Fin p → ℝ) (k : ℕ)
    (hrun : ∀ x, (E x).run =
      (Vector.ofFn (normalizedMass (W x)), Multiplicative.ofAdd (p * (k + 2))))
    (hw : ∀ a, RealCost Γ k (fun x ↦ W x a)) :
    VectorEval Γ E := by
  apply VectorEval.of_run (fun x ↦ normalizedMass (W x)) _ hrun
  let F : Fin p → Wire Ω := fun a x ↦ (W x a : ℂ)
  let z : Ω → ℝ := fun x ↦ ∑ a, W x a
  let Δ := Γ ∪ Set.range F
  let Λ := Δ ∪ {fun x ↦ (z x : ℂ)}
  have hf : Builds Γ (p * k) (Set.range F) := by
    simpa only [Fintype.card_fin] using family F hw
  have hz : RealCost Δ p z := by
    have h (a : Fin p) : Cost Δ 0 (F a) := wire (Or.inr ⟨a, rfl⟩)
    simpa only [Fintype.card_fin, Nat.zero_add, Nat.mul_one, RealCost, z, Complex.ofReal_sum, F] using sum F h
  have hq (a : Fin p) : RealCost Λ 1 (fun x ↦ normalizedMass (W x) a) := by
    have ha : RealCost Λ 0 (fun x ↦ W x a) := wire (Or.inl (Or.inr ⟨a, rfl⟩))
    have ht : RealCost Λ 0 z := wire (Or.inr rfl)
    exact real_div ha ht
  have out := family (fun a : Fin p ↦ fun x ↦ (normalizedMass (W x) a : ℂ)) hq
  simp only [Fintype.card_fin, Nat.mul_one] at out
  exact (hf.seq (hz.seq out)).bound (by rw [Nat.mul_add, Nat.mul_two])

end PEPSProofs.Circuit

import PEPSProofs.CircuitVector
import PEPSProofs.TorusMultiBallCost
import PEPSProofs.DenseBathSamplingBasis

/-! Reuse a circuit after a change of input. In particular, a rotation
is charged once when several draws read the same transformed tensor. -/

namespace PEPSProofs.Circuit

open ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

variable {Ω Ψ : Type} {Γ Δ : Set (Wire Ω)} {k : ℕ}

/-- Substitution of wires does not duplicate the substituted computation. -/
theorem Builds.pullback (h : Builds Γ k Δ) (A : Ψ → Ω) :
    Builds ((fun f ↦ f ∘ A) '' Γ) k ((fun f ↦ f ∘ A) '' Δ) := by
  induction h with
  | read hs => exact Builds.read (Set.image_mono hs)
  | const c => rw [Set.image_singleton]; exact Builds.const c
  | add _ _ ha hb =>
    rw [Set.image_singleton] at ha hb ⊢
    exact ha.add hb
  | sub _ _ ha hb =>
    rw [Set.image_singleton] at ha hb ⊢
    exact ha.sub hb
  | mul _ _ ha hb =>
    rw [Set.image_singleton] at ha hb ⊢
    exact ha.mul hb
  | div _ _ ha hb =>
    rw [Set.image_singleton] at ha hb ⊢
    exact ha.div hb
  | conj _ ha =>
    rw [Set.image_singleton] at ha ⊢
    exact ha.conj
  | re _ ha =>
    rw [Set.image_singleton] at ha ⊢
    exact ha.re
  | threshold t u v _ ha =>
    rw [Set.image_singleton] at ha ⊢
    exact ha.threshold t u v
  | both _ _ ha hb =>
    rw [Set.image_union]
    exact ha.both hb
  | seq _ _ ha hb =>
    rw [Set.image_union] at hb
    exact ha.seq hb
  | inputs _ hs ih => exact ih.inputs (Set.image_mono hs)
  | outputs _ hs ih => exact ih.outputs (Set.image_mono hs)
  | bound _ hn ih => exact ih.bound hn

theorem VectorEval.comp {p : ℕ} {E : Ω → Arithmetic (Vector ℝ p)}
    (he : VectorEval Γ E) (A : Ψ → Ω) {Λ : Set (Wire Ψ)}
    (hA : (fun f ↦ f ∘ A) '' Γ ⊆ Λ) :
    VectorEval Λ (fun y ↦ E (A y)) := by
  obtain ⟨c, hc, hb⟩ := he
  refine ⟨c, fun y ↦ hc (A y), ?_⟩
  apply ((hb.pullback A).inputs hA).outputs
  rintro _ ⟨a, rfl⟩
  exact ⟨_, ⟨a, rfl⟩, rfl⟩

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Compute all entries of the physical basis change simultaneously. -/
theorem basis (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) :
    Builds rows (denseBathBasisRowsCount L D p)
      ((fun f ↦ f ∘ basisRows W) '' (rows (D := D))) := by
  let I := (v : TorusVertex L L) × (Fin p × SiteIndex (torusGraph L L) D v)
  let F : I → Wire (SquareTorusRows L D p) := fun x A ↦ basisRows W A x.1 x.2.1 x.2.2
  have h (x : I) : Cost rows (p * (1 + 1)) (F x) := by
    let c := fun b ↦ (W x.1 : Matrix (Fin p) (Fin p) ℂ) x.2.1 b
    have term (b : Fin p) : Cost (rows (D := D)) 1 (fun A ↦ c b * A x.1 b x.2.2) :=
      (Builds.const (c b)).mul (input x.1 b x.2.2)
    simpa only [Fintype.card_fin, F, c, basisRows] using
      sum (fun b (A : SquareTorusRows L D p) ↦ c b * A x.1 b x.2.2) term
  have hc : Fintype.card I * (p * (1 + 1)) = denseBathBasisRowsCount L D p := by
    simp only [I, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      TorusArithmetic.squareSiteIndex_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [ZMod.card, denseBathBasisRowsCount]
    ring
  rw [← hc]
  apply (family F h).outputs
  rintro _ ⟨_, ⟨v, s, i, rfl⟩, rfl⟩
  exact ⟨⟨v, s, i⟩, rfl⟩

end PEPSProofs.Circuit

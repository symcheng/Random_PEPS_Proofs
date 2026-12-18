import PEPSProofs.CircuitTransfer
import PEPSProofs.TorusMultiBallCost

/-! Circuit bounds for the identity-background contractions used in
`fd:prop:reduction`. The Gram entries are computed once for the whole sweep. -/

namespace PEPSProofs.Circuit

variable {Ω : Type} {Γ : Set (Wire Ω)}

theorem activityEntry {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D p : ℕ} (A : Ω → SiteRows G D p)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i))
    (U : Finset V) (v : V) (i j : SiteIndex G D v) :
    Cost Γ (3 * p + 2) (fun x ↦ activityOperators (A x) U v i j) := by
  by_cases hv : v ∈ U
  · simp only [activityOperators, ite_eq_left hv, activeGram, Matrix.of_apply]
    have hdot := sum (Γ := Γ) (n := 2)
      (fun (s : Fin p) x ↦ A x v s i * star (A x v s j))
      (fun s ↦ Builds.mul (hA v s i) (Builds.conj (hA v s j)))
    refine (Builds.mul (Builds.const ((p : ℂ)⁻¹)) hdot).bound ?_
    rw [Fintype.card_fin]
    omega
  · simp only [activityOperators, ite_eq_right hv]
    exact (Builds.const _).bound (Nat.zero_le _)

open TNLean.PEPS (TorusVertex torusGraph torusBondNetwork)
open TorusArithmetic (pairedRectSite pairedRectOperator doubleContraction_eq_rectangularBondNetwork
  rectangularActivityCount)

/-- Evaluate a normalized partial contraction on a periodic rectangle. Each
site entry is available throughout the row transfer after a single computation. -/
theorem activity {W H D p : ℕ} [NeZero W] [NeZero H]
    [Fact (1 < W)] [Fact (1 < H)] [Fact (2 < W)] [Fact (2 < H)]
    (A : Ω → SiteRows (torusGraph W H) D p)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (U : Finset (TorusVertex W H)) :
    RealCost Γ (rectangularActivityCount W H D p) (fun x ↦ partialContraction (A x) U) := by
  let K := Fin D × Fin D
  let a := fun x ↦ pairedRectOperator (activityOperators (A x) U)
  let entries (q : TorusVertex W H × K × K × K × K) : Wire Ω := fun x ↦ a x q.1 q.2
  have hentries := family (Γ := Γ) (n := 3 * p + 2) entries (by
    intro q
    dsimp only [entries, a, pairedRectOperator, pairedRectSite]
    exact activityEntry A hA U q.1 _ _)
  have hnet := periodic (Γ := Γ ∪ Set.range entries) (K := K) a
    (fun v q ↦ wire (Or.inr ⟨(v, q), rfl⟩))
  -- The normalization depends only on the fixed dimensions.
  have hscale : RealCost Γ (2 * (W * H))
      (fun _ ↦ (D : ℝ) ^ Fintype.card (ManyBody.Edge (torusGraph W H))) :=
    (Builds.const _).bound (Nat.zero_le _)
  simp only [partialContraction, doubleContraction_eq_rectangularBondNetwork]
  refine (real_div (a := fun x ↦ (torusBondNetwork (a x) 1 1).re)
    (hentries.seq hnet).re hscale).bound (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    TorusVertex, TorusSlice, K, rectangularActivityCount]
  ring

end PEPSProofs.Circuit

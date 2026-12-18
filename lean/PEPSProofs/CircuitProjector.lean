import PEPSProofs.FiveFullProjector
import PEPSProofs.CircuitActivity
import PEPSProofs.CircuitTransport

/-! Arithmetic circuits for the projected and ordinary local readouts in the
proof of `ext:cor:frontierobservables`. The measurement vectors and the
geometry are fixed independently of the tensor input. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut exteriorCut torusProjectorEstimateAtRadius torusProjectorEstimateAtRadius_run)
open TorusArithmetic (multiBallActivityCount fixedClusterBornCount squareSiteIndex_card)

variable {Ω : Type} {Γ : Set (Wire Ω)}
variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Sweep only the guarded footprint of the balls around the measured sites. -/
theorem multiBall (hD : D ≠ 0) (X : Finset (TorusVertex L L)) (hX : X.Nonempty) (r : ℕ)
    (A : Ω → SquareTorusRows L D p) (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) :
    RealCost Γ (multiBallActivityCount X r D p)
      (fun x ↦ partialContraction (A x) (torusMultiBall X r)) := by
  have hs := torusMultiFootprint_sizes X hX (Fact.out : 2 < L) r
  let _ : NeZero (torusMultiWidth X r) := ⟨by omega⟩
  let _ : NeZero (torusMultiHeight X r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiWidth X r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiHeight X r) := ⟨by omega⟩
  let _ : Fact (2 < torusMultiWidth X r) := ⟨hs.1⟩
  let _ : Fact (2 < torusMultiHeight X r) := ⟨hs.2.1⟩
  let B := torusMultiBall X r
  let iso := torusMultiSupportIso X r B (Finset.Subset.refl B)
  rw [funext fun x ↦ partialContraction_transportRows iso (A x) hD]
  exact activity (fun x ↦ iso.transportRows (A x)) (transport iso A hA) _

noncomputable def collapsed (X : Finset (TorusVertex L L)) (φ : X → Fin p → ℂ)
    (q : (v : X) × SiteIndex (torusGraph L L) D v.1) : Wire (SquareTorusRows L D p) :=
  fun T ↦ ∑ s, star (φ q.1 s) * T q.1.1 s q.2

/-- Materialize one collapsed row for each virtual index of each measured site. -/
theorem prepare (X : Finset (TorusVertex L L)) (φ : X → Fin p → ℂ) :
    Builds rows (X.card * D ^ 4 * (3 * p)) (Set.range (collapsed (D := D) X φ)) := by
  have h (q : (v : X) × SiteIndex (torusGraph L L) D v.1) :
      Cost rows (3 * p) (collapsed X φ q) := by
    let F : Fin p → Wire (SquareTorusRows L D p) :=
      fun s T ↦ star (φ q.1 s) * T q.1.1 s q.2
    have hF (s : Fin p) : Cost rows 2 (F s) := by
      have hT : Cost rows 0 (fun T : SquareTorusRows L D p ↦ T q.1.1 s q.2) :=
        wire ⟨q.1.1, s, q.2, rfl⟩
      exact Builds.mul (Builds.conj (Builds.const (φ q.1 s))) hT
    have hs := sum F hF
    rw [Fintype.card_fin, Nat.mul_comm p] at hs
    exact hs
  simpa only [Fintype.card_sigma, squareSiteIndex_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul] using family (collapsed X φ) h

variable [NeZero p]

omit [Fact (2 < L)] in
theorem projected (c : Cut (torusGraph L L)) (φ : c.removed → Fin p → ℂ)
    (v : TorusVertex L L) (s : Fin p) (i : SiteIndex (torusGraph L L) D v) :
    Cost (rows ∪ Set.range (collapsed (D := D) c.removed φ)) 0
      (fun T ↦ c.projectedSiteRows T φ v s i) := by
  by_cases hv : v ∈ c.removed
  · simp only [Cut.projectedSiteRows, dite_eq_left hv]
    by_cases hs : s = 0
    · simp only [ite_eq_left hs]
      exact wire (Or.inr ⟨⟨⟨v, hv⟩, i⟩, rfl⟩)
    · simp only [ite_eq_right hs]
      exact Builds.const 0
  · simp only [Cut.projectedSiteRows, dite_eq_right hv]
    exact wire (Or.inl ⟨v, s, i, rfl⟩)

/-- The fixed-radius Born estimate fits its recorded operation budget.
For an empty set of sites the output is the free constant one. -/
theorem projector (hD : D ≠ 0) (X : Finset (TorusVertex L L)) (φ : X → Fin p → ℂ) (r : ℕ) :
    RealCost (rows (L := L) (D := D) (p := p))
      (if X.Nonempty then fixedClusterBornCount X r D p else 0)
      (fun T ↦ (torusProjectorEstimateAtRadius X φ r T).run.1) := by
  by_cases hX : X.Nonempty
  · rw [ite_eq_left hX]
    simp only [torusProjectorEstimateAtRadius_run hD]
    let c := exteriorCut (torusGraph L L) X
    have hnum : RealCost rows (X.card * D ^ 4 * (3 * p) + multiBallActivityCount X r D p)
        (fun T : SquareTorusRows L D p ↦
          partialContraction (c.projectedSiteRows T φ) (torusMultiBall X r)) :=
      (prepare (D := D) X φ).seq (multiBall hD X hX r
        (fun T ↦ c.projectedSiteRows T φ) (projected c φ))
    have hden := multiBall (Γ := rows) hD X hX r (fun T : SquareTorusRows L D p ↦ T)
      (fun v s i ↦ wire ⟨v, s, i, rfl⟩)
    simpa only [fixedClusterBornCount, two_mul, Nat.add_assoc] using real_div hnum hden
  · simp only [ite_eq_right hX, torusProjectorEstimateAtRadius, dite_eq_right hX,
      TNLean.MPS.AreaLaw.RationalContractionCost.run_pure]
    exact Builds.const ((1 : ℝ) : ℂ)

end PEPSProofs.Circuit

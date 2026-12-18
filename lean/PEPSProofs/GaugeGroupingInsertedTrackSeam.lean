import PEPSProofs.GaugeGroupingInsertedGluing
import PEPSProofs.GaugeGroupingTrackSeam

/-! A native rectangular seam needs only its three track labels, also with internal records. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

private abbrev Internal (R : Finset V) := {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}

/-- The track-seam contraction also permits arbitrary records strictly inside the two pieces. -/
theorem graphOpenInsertedRegion_union_trackSeam {d : ℕ} [NeZero d] {P : V → Type*}
    (R S : Finset V) (hd : Disjoint R S)
    (K : Internal (Γ := Γ) (R ∪ S) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e : RegionJoiningEdge (Γ := Γ) R S, K ⟨e.val, e.property.1⟩ = 1)
    (A : (v : V) → (IncidentEdge Γ v → Fin d) → P v → ℂ)
    (θ : Boundary (Γ := Γ) (R ∪ S) → Fin d) (σ : (v : (R ∪ S : Finset V)) → P v.val)
    (E : Fin 7 ≃ RegionJoiningEdge (Γ := Γ) R S)
    (F : (RegionJoiningEdge (Γ := Γ) R S → Fin d) → ℂ)
    (hF : ∀ μ, F μ =
      graphOpenInsertedRegion R
        (fun e ↦ K ⟨e.val, Finset.mem_union_left _ e.property.1, Finset.mem_union_left _ e.property.2⟩)
        A (finiteGluingBoundary R S R 0 μ θ) (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
      graphOpenInsertedRegion S
        (fun e ↦ K ⟨e.val, Finset.mem_union_right _ e.property.1, Finset.mem_union_right _ e.property.2⟩)
        A (finiteGluingBoundary R S S 0 μ θ) (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩))
    (hz : ∀ μ, ¬ (∀ j, j ∉ Set.range gateTrackRow → μ (E j) = 0) → F μ = 0) :
    graphOpenInsertedRegion (R ∪ S) K A θ σ =
      ∑ x : Fin 3 → Fin d, F (fillGateTrackRow x ∘ E.symm) := by
  classical
  rw [graphOpenInsertedRegion_union_identity_seam 0 R S hd K hK A θ σ]
  simp_rw [← hF]
  rw [← (E.arrowCongr (Equiv.refl (Fin d))).sum_comp]
  change (∑ q : Fin 7 → Fin d, F (q ∘ E.symm)) = _
  apply sum_gateTrackRow
  intro q hq
  exact hz (q ∘ E.symm) (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hq)

end PEPSProofs.GaugeGrouping

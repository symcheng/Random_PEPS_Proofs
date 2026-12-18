import PEPSProofs.GaugeGroupingRectangleTrackCoordinates
import PEPSProofs.GaugeGroupingInsertedTrackSeam

/-! Multiplication of the three open track matrices of native inserted rectangles. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- Transport a native open coefficient and its existing boundary data across a rectangle union equality. -/
theorem graphOpenInsertedRegion_transport {p d : ℕ} {R S : Region (L := L)} (h : R = S)
    (K : Internal S → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (θ : Boundary S → Fin d) (σ : Sites S → Fin p) :
    graphOpenInsertedRegion R
      (fun e ↦ K ⟨e.val, h ▸ e.property⟩) A (fun e ↦ θ ⟨e.val, h ▸ e.property⟩)
      (fun v ↦ σ ⟨v.val, h ▸ v.property⟩) =
      graphOpenInsertedRegion S K A θ σ := by
  cases h
  rfl

/-- The two supported track maps multiply when every off-track seam label
eliminates the open contraction of at least one component. -/
theorem graphOpenInsertedRegion_rectangle_track_product {p d a b n m : ℕ} [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (M N : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a + n) b m 7
    ∀ (K : Internal (R ∪ S) → Matrix (Fin d) (Fin d) ℂ)
    (_ : ∀ e : RegionJoiningEdge (Γ := torusGraph L L) R S, K ⟨e.val, e.property.1⟩ = 1)
    (θ : Boundary (R ∪ S) → Fin d) (_ : gaugeStripSupported a b (n + m) θ)
    (σ : Sites (R ∪ S) → Fin p),
    let left := graphOpenInsertedRegion R
        (fun e ↦ K ⟨e.val, Finset.mem_union_left _ e.property.1, Finset.mem_union_left _ e.property.2⟩)
        A
    let right := graphOpenInsertedRegion S
        (fun e ↦ K ⟨e.val, Finset.mem_union_right _ e.property.1, Finset.mem_union_right _ e.property.2⟩)
        A
    let σl (v : Sites R) := σ ⟨v.val, Finset.mem_union_left _ v.property⟩
    let σr (v : Sites S) := σ ⟨v.val, Finset.mem_union_right _ v.property⟩
    (∀ θl, gaugeStripSupported a b n θl →
      left θl σl = M (θl ∘ gaugeStripTrack ha hn (by omega) hy true)
        (θl ∘ gaugeStripTrack ha hn (by omega) hy false)) →
    (∀ θr, gaugeStripSupported (a + n) b m θr →
      right θr σr = N (θr ∘ gaugeStripTrack (by omega) hm hx hy true)
        (θr ∘ gaugeStripTrack (by omega) hm hx hy false)) →
    (∀ μ, ¬ (∀ j, j ∉ Set.range gateTrackRow → μ (gaugeRectangleSeamEquiv hn hm hx hy j) = 0) →
      left (finiteGluingBoundary R S R 0 μ θ) σl = 0 ∨ right (finiteGluingBoundary R S S 0 μ θ) σr = 0) →
    graphOpenInsertedRegion (R ∪ S) K A θ σ = (N * M)
      (fun i ↦ θ ⟨gaugeStripSideEdge a b (n + m) true i, by
        dsimp [R, S]; rw [gaugeRectangle_union]; exact gaugeStripSideEdge_boundary ha (by omega) (by omega) hy true i⟩)
      (fun i ↦ θ ⟨gaugeStripSideEdge a b (n + m) false i, by
        dsimp [R, S]; rw [gaugeRectangle_union]; exact gaugeStripSideEdge_boundary ha (by omega) (by omega) hy false i⟩) := by
  classical
  intro R S K hK θ hθ σ left right σl σr hleft hright hzero
  let E := gaugeRectangleSeamEquiv (L := L) hn hm hx hy
  let f (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d) :=
    left (finiteGluingBoundary R S R 0 μ θ) σl * right (finiteGluingBoundary R S S 0 μ θ) σr
  have hz (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d)
      (h : ¬ (∀ j, j ∉ Set.range gateTrackRow → μ (E j) = 0)) : f μ = 0 := by
    rcases hzero μ h with hz | hz
    · unfold f; rw [hz, zero_mul]
    · unfold f; rw [hz, mul_zero]
  rw [graphOpenInsertedRegion_union_trackSeam R S gaugeRectangle_disjoint K hK A θ σ E f (fun _ ↦ rfl) hz,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d := fillGateTrackRow z ∘ E.symm
  have hμ (j : Fin 7) (hj : j ∉ Set.range gateTrackRow) : μ (E j) = 0 := by
    simp only [μ, Function.comp_apply, Equiv.symm_apply_apply]
    exact fillGateTrackRow_offTrack z j hj
  obtain ⟨hl,hr⟩ := gaugeRectangleTrack_supported_inherited ha hn hm hx hy θ hθ μ hμ
  have hmid (i : Fin 3) : μ (E (gateTrackRow i)) = z i := by
    simp only [μ, Function.comp_apply, Equiv.symm_apply_apply, fillGateTrackRow_gateTrackRow]
  have hlabels (i : Fin 3) := gaugeRectangleTrack_labels_inherited ha hn hm hx hy θ μ i
  change f μ = _
  unfold f
  rw [hleft _ hl, hright _ hr, mul_comm]
  congr 1
  · congr 1
    · funext i; exact (hlabels i).2.2.2
    · funext i; exact (hlabels i).2.2.1.trans (hmid i)
  · congr 1
    · funext i; exact (hlabels i).2.1.trans (hmid i)
    · funext i; exact (hlabels i).1

end PEPSProofs.GaugeGrouping

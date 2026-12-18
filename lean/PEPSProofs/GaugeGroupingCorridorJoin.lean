import PEPSProofs.GaugeGroupingCorridorSupport
import PEPSProofs.GaugeGroupingInsertedTrackProduct

/-! The native corridor supplies the required vanishing on both seams to the endpoint strips. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- When the corridor is the right component, all inactive shared rows vanish. -/
theorem nativeCorridor_open_kills_westSeam {p d a b n c : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hx : a + n + (c + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a + n) b (c + 1) 7
    ∀ (K : Internal S → Matrix (Fin d) (Fin d) ℂ)
      (θ : Boundary (R ∪ S) → Fin d) (σ : Sites S → Fin p)
      (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d),
    ¬ (∀ j, j ∉ Set.range gateTrackRow →
      μ (gaugeRectangleSeamEquiv hn (by omega) hx hy j) = 0) →
    graphOpenInsertedRegion S K (nativeCorridorTensor hx.le hy)
      (finiteGluingBoundary R S S 0 μ θ) σ = 0 := by
  intro R S K θ σ μ hμ
  push Not at hμ
  obtain ⟨j,hj,hz⟩ := hμ
  let J := gaugeRectangleSeamEquiv (L := L) hn (by omega) hx hy j
  let e : Boundary S := ⟨J.val, (regionJoiningEdge_boundary R S gaugeRectangle_disjoint J).2⟩
  have hread : finiteGluingBoundary R S S 0 μ θ e = μ J := finiteGluingBoundary_eq_of_seam μ θ e J rfl
  apply graphOpenInsertedRegion_nativeCorridor_off_track (by omega) hx hy h₇ _ σ K e
  · rw [hread]
    exact hz
  · rintro ⟨east,i,hi⟩
    exact (gaugeRectangleSeam_off_tracks ha hn hx hy j hj).2
      ⟨east,i,(congrArg Subtype.val hi).trans (gaugeRectangleSeamEquiv_val hn (by omega) hx hy j)⟩

/-- When the corridor is the left component, all inactive shared rows vanish. -/
theorem nativeCorridor_open_kills_eastSeam {p d a b c m : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hm : 0 < m) (hx : a + (c + 1) + m < L) (hy : b + 7 ≤ L) (h₇ : 7 < L) :
    let R : Region (L := L) := torusContiguousRectangle a b (c + 1) 7
    let S : Region (L := L) := torusContiguousRectangle (a + (c + 1)) b m 7
    ∀ (K : Internal R → Matrix (Fin d) (Fin d) ℂ)
      (θ : Boundary (R ∪ S) → Fin d) (σ : Sites R → Fin p)
      (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d),
    ¬ (∀ j, j ∉ Set.range gateTrackRow →
      μ (gaugeRectangleSeamEquiv (by omega) hm hx hy j) = 0) →
    graphOpenInsertedRegion R K (nativeCorridorTensor (by omega : a + (c + 1) ≤ L) hy)
      (finiteGluingBoundary R S R 0 μ θ) σ = 0 := by
  intro R S K θ σ μ hμ
  push Not at hμ
  obtain ⟨j,hj,hz⟩ := hμ
  let J := gaugeRectangleSeamEquiv (L := L) (by omega) hm hx hy j
  let e : Boundary R := ⟨J.val, (regionJoiningEdge_boundary R S gaugeRectangle_disjoint J).1⟩
  have hread : finiteGluingBoundary R S R 0 μ θ e = μ J := finiteGluingBoundary_eq_of_seam μ θ e J rfl
  apply graphOpenInsertedRegion_nativeCorridor_off_track ha (by omega : a + (c + 1) < L) hy h₇ _ σ K e
  · rw [hread]
    exact hz
  · rintro ⟨east,i,hi⟩
    exact (gaugeRectangleSeam_off_tracks ha (by omega) hx hy j hj).1
      ⟨east,i,(congrArg Subtype.val hi).trans (gaugeRectangleSeamEquiv_val (by omega) hm hx hy j)⟩

end PEPSProofs.GaugeGrouping

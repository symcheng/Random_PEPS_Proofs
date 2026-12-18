import PEPSProofs.GaugeGroupingCorridorJoin
import PEPSProofs.GaugeGroupingOpenInsertedCoefficients

/-! An off-track label at the east of a strip followed by a corridor remains impossible after gluing. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}
private abbrev Joining (R S : Region (L := L)) := RegionJoiningEdge (Γ := torusGraph L L) R S

/-- A corridor's off-track exterior edge forces the whole left-strip-and-corridor coefficient to zero. -/
theorem nativeGateCorridor_open_off_east_track {p d a b n c m : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + (n + (c + 1)) + m < L)
    (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ v ∈ torusContiguousRectangle (a + n) b (c + 1) 7,
      A v = nativeCorridorTensor (show a + n + (c + 1) ≤ L by omega) hy v)
    (hK : ∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1)
    (j : Fin 7) (hj : j ∉ Set.range gateTrackRow) :
    let H : Region (L := L) := torusContiguousRectangle a b (n + (c + 1)) 7
    let Q : Region (L := L) := torusContiguousRectangle (a + (n + (c + 1))) b m 7
    let J := gaugeRectangleSeamEquiv (show 0 < n + (c + 1) by omega) hm hx hy j
    let e : Boundary H := ⟨J.val, (regionJoiningEdge_boundary H Q gaugeRectangle_disjoint J).1⟩
    ∀ (θ : Boundary H → Fin d) (σ : Sites H → Fin p),
    θ e ≠ 0 → graphOpenInsertedRegion H (fun f ↦ K f.val) A θ σ = 0 := by
  intro H Q J e θ σ hz
  let R : Region (L := L) := torusContiguousRectangle a b n 7
  let S : Region (L := L) := torusContiguousRectangle (a + n) b (c + 1) 7
  let T : Region (L := L) := torusContiguousRectangle (a + n + (c + 1)) b m 7
  have hH : R ∪ S = H := gaugeRectangle_union a b n (c + 1) 7
  let J' := gaugeRectangleSeamEquiv (L := L) (show 0 < c + 1 by omega) hm
    (show a + n + (c + 1) + m < L by omega) hy j
  let e' : Boundary S := ⟨J'.val, (regionJoiningEdge_boundary S T gaugeRectangle_disjoint J').1⟩
  have he : e'.val = e.val := by
    change J'.val = J.val
    exact (gaugeRectangleSeamEquiv_val (by omega) hm (show a + n + (c + 1) + m < L by omega) hy j).trans
      ((by simp only [gaugeRectangleSeamEdge, add_assoc] :
        (gaugeRectangleSeamEdge (a + n) b (c + 1) j : Edge (torusGraph L L)) =
          gaugeRectangleSeamEdge a b (n + (c + 1)) j).trans
        (gaugeRectangleSeamEquiv_val (by omega) hm hx hy j).symm)
  have he' : IsRegionBoundaryEdge (R ∪ S) e'.val := hH.symm ▸ (he.symm ▸ e.property)
  have hKR (f : Joining R S) : K f.val = 1 := by
    let E := gaugeRectangleSeamEquiv (L := L) hn (show 0 < c + 1 by omega)
      (show a + n + (c + 1) < L by omega) hy
    obtain ⟨k,hk⟩ := E.surjective f
    rw [← hk, gaugeRectangleSeamEquiv_val]
    exact hK k
  rw [← graphOpenInsertedRegion_transport hH (fun f ↦ K f.val) A θ σ]
  apply graphOpenInsertedRegion_union_right_zero (0 : Fin d) R S gaugeRectangle_disjoint
    (fun f ↦ K f.val) hKR A _ _ e' he'
  intro θ' hr
  rw [graphOpenInsertedRegion_congr_site S _ _ _ hA]
  apply graphOpenInsertedRegion_nativeCorridor_off_track (show 0 < a + n by omega)
    (show a + n + (c + 1) < L by omega) hy h₇ θ' _ _ e'
  · rw [hr]
    exact fun h ↦ hz ((congrArg θ (Subtype.ext he)).symm.trans h)
  · rintro ⟨east,i,hi⟩
    exact (gaugeRectangleSeam_off_tracks (show 0 < a + n by omega) (show 0 < c + 1 by omega)
      (show a + n + (c + 1) + m < L by omega) hy j hj).1
      ⟨east,i,(congrArg Subtype.val hi).trans (gaugeRectangleSeamEquiv_val (by omega) hm (show a + n + (c + 1) + m < L by omega) hy j)⟩

end PEPSProofs.GaugeGrouping

import PEPSProofs.GaugeGroupingTileTorus
import PEPSProofs.GaugeGroupingTrackSeam

/-! The square gate tile in the common low-to-high order of the three seam wires. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

/-- The west and east ports of each of the three track rows. -/
def gateTileTrackEdge (east : Bool) (i : Fin 3) : GateTileEdge :=
  .inl (if east then 6 else 0, gateTrackRow i)

theorem gateTileTrackEdge_isBoundary (east : Bool) (i : Fin 3) :
    gateTileIsBoundary (gateTileTrackEdge east i) := by
  cases east <;> fin_cases i <;> decide

set_option maxRecDepth 4000 in
theorem gateTile_activeBoundary_iff_track (upper : Bool) (e : GateTileEdge) :
    gateTileIsBoundary e ∧ e ∈ gateTileActiveEdges upper ↔
      ∃ east i, gateTileTrackEdge east i = e := by
  have he : e ∈ ((Finset.univ : Finset GateTileEdge).filter gateTileIsBoundary) ∩
      gateTileActiveEdges upper ↔ gateTileIsBoundary e ∧ e ∈ gateTileActiveEdges upper := by simp
  rw [← he, gateTile_activeBoundary]
  have h :
      insert (gateTileIdleExit upper) (gateTileRouteList.toFinset.image (gateTileAnchor upper)) =
        Finset.univ.image (fun k : Bool × Fin 3 ↦ gateTileTrackEdge k.1 k.2) := by
    cases upper <;> decide
  rw [h, Finset.mem_image]
  constructor
  · rintro ⟨⟨east, i⟩, _, he⟩
    exact ⟨east, i, he⟩
  · rintro ⟨east, i, he⟩
    exact ⟨(east, i), Finset.mem_univ _, he⟩

/-- The native gate places its interacting pair first, in north/east port order. -/
def gateTileTrackData {X : Type*} (upper : Bool) (x : Fin 3 → X) : (X × X) × X :=
  if upper then ((x 2, x 1), x 0) else ((x 1, x 0), x 2)

private def gateTileTrackRoute (upper east : Bool) (i : Fin 3) : GateTileRoute :=
  (if upper then
    (if east then ![.idle, .lowerOutput, .upperOutput] else ![.idle, .lowerInput, .upperInput])
  else if east then ![.lowerOutput, .upperOutput, .idle] else ![.lowerInput, .upperInput, .idle]) i

private theorem gateTileTrackEdge_mem_route (upper east : Bool) (i : Fin 3) :
    gateTileTrackEdge east i ∈ gateTileRouteEdges upper (gateTileTrackRoute upper east i) := by
  cases upper <;> cases east <;> fin_cases i <;> decide

theorem gateTileBoundaryLabel_track {d : ℕ} [NeZero d] (upper east : Bool)
    (x y : Fin 3 → Fin d) (i : Fin 3) :
    gateTileBoundaryLabel upper (gateTileTrackData upper x) (gateTileTrackData upper y)
      (gateTileTrackEdge east i) = (if east then y else x) i := by
  unfold gateTileBoundaryLabel
  rw [gateTileAssignment_on_route _ _ _ (gateTileTrackEdge_mem_route upper east i)]
  cases upper <;> cases east <;> fin_cases i <;> rfl

theorem gateTileBoundaryLabel_inactive {d : ℕ} [NeZero d] (upper : Bool)
    (x y : (Fin d × Fin d) × Fin d) (e : GateTileEdge) (hn : e ∉ gateTileActiveEdges upper) :
    gateTileBoundaryLabel upper x y e = 0 := by
  have he : e ≠ gateTileIdleExit upper := by
    intro h
    apply hn
    rw [h, gateTileActiveEdges, List.mem_toFinset, List.mem_flatMap]
    exact ⟨.idle, by decide, gateTileIdleExit_mem upper⟩
  rw [gateTileBoundaryLabel, ite_eq_right he, gateTileAssignment_unused _ _ hn]

/-- The matrix in the common low-to-high track coordinates. -/
def gateTileTrackMatrix {d : ℕ} (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ := fun y x ↦
  if (gateTileTrackData upper x).2 = (gateTileTrackData upper y).2
    then G (gateTileTrackData upper y).1 (gateTileTrackData upper x).1 else 0

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The actual exposed bond of a specified gate track. -/
noncomputable def nativeGateTileTrack (hL : 8 ≤ L) (a b : ZMod L) (east : Bool) (i : Fin 3) :
    {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} :=
  ⟨gateTileTorusEdge hL a b (gateTileTrackEdge east i),
    (gateTileTorusEdge_boundary_iff hL a b _).2 (gateTileTrackEdge_isBoundary east i)⟩

/-- Any native boundary label supported on the track ports gives exactly the gate coefficient. -/
theorem nativeGateTile_openRegion_tracks {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} → Fin d)
    (hs : ∀ e, (¬ ∃ east i, nativeGateTileTrack hL a b east i = e) → θ e = 0) :
    graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper G)
      (gateTileTorusRegion hL a b) θ (fun _ ↦ 0) =
      gateTileTrackMatrix upper G (θ ∘ nativeGateTileTrack hL a b true)
        (θ ∘ nativeGateTileTrack hL a b false) := by
  let R := gateTileTorusRegion hL a b
  let x := θ ∘ nativeGateTileTrack hL a b false
  let y := θ ∘ nativeGateTileTrack hL a b true
  have hθ : θ = nativeGateTileBoundary hL a b upper
      (gateTileTrackData upper x) (gateTileTrackData upper y) := by
    funext e
    let E := gateTileTorusIncidentEquiv hL a b
    let f := E.symm ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩
    have hfe : gateTileTorusEdge hL a b f = e.val :=
      congrArg Subtype.val (E.apply_symm_apply ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩)
    have hb : gateTileIsBoundary f := (gateTileTorusEdge_boundary_iff hL a b f).1 (hfe ▸ e.property)
    change θ e = gateTileBoundaryLabel upper (gateTileTrackData upper x) (gateTileTrackData upper y) f
    by_cases hf : f ∈ gateTileActiveEdges upper
    · obtain ⟨east, i, hi⟩ := (gateTile_activeBoundary_iff_track upper f).mp ⟨hb, hf⟩
      have he : nativeGateTileTrack hL a b east i = e := Subtype.ext
        ((congrArg (gateTileTorusEdge hL a b) hi).trans hfe)
      rw [← hi, ← he, gateTileBoundaryLabel_track]
      cases east <;> rfl
    · have ho : ¬ ∃ east i, nativeGateTileTrack hL a b east i = e := by
        rintro ⟨east, i, hi⟩
        have he : gateTileTrackEdge east i = f :=
          (gateTileTorusEdge hL a b).injective ((congrArg Subtype.val hi).trans hfe.symm)
        exact hf ((gateTile_activeBoundary_iff_track upper f).mpr ⟨east, i, he⟩).2
      rw [hs e ho, gateTileBoundaryLabel_inactive _ _ _ _ hf]
  change graphOpenRegionNetwork _ _ θ _ = gateTileTrackMatrix upper G y x
  rw [hθ, nativeGateTile_openRegion]
  rfl

/-- Every exposed west port outside the three track rows is inactive. -/
theorem gateTile_west_inactive (upper : Bool) (j : Fin 7) (hj : j ∉ Set.range gateTrackRow) :
    (Sum.inl (0, j) : GateTileEdge) ∉ gateTileActiveEdges upper := by
  intro h
  obtain ⟨east, i, he⟩ := (gateTile_activeBoundary_iff_track upper (.inl (0, j))).mp
    ⟨Or.inl rfl, h⟩
  exact hj ⟨i, congrArg Prod.snd (Sum.inl.inj he)⟩

end PEPSProofs.GaugeGrouping

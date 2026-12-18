import PEPSProofs.GaugeGroupingCorridorExternal

/-! The three corridor tracks compose with two arbitrary verified endpoint strips. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}
private abbrev Joining (R S : Region (L := L)) := RegionJoiningEdge (Γ := torusGraph L L) R S

/-- Pull back an actual site's physical index through a region inclusion. -/
def restrictNativePhysical {p : ℕ} {R S : Region (L := L)} (h : R ⊆ S)
    (σ : Sites S → Fin p) : Sites R → Fin p := fun v ↦ σ ⟨v.val, h v.property⟩

/-- Open track implementation with specified physical output, allowing records on internal bonds. -/
def InsertedTrackImplementation {p d a b n : ℕ} [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hx : a + n < L) (hy : b + 7 ≤ L)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (σ : Sites (L := L) (torusContiguousRectangle a b n 7) → Fin p)
    (M : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) : Prop :=
  ∀ θ : Boundary (L := L) (torusContiguousRectangle a b n 7) → Fin d,
    gaugeStripSupported a b n θ →
    graphOpenInsertedRegion (torusContiguousRectangle a b n 7) (fun e ↦ K e.val) A θ σ =
      M (θ ∘ gaugeStripTrack ha hn hx hy true) (θ ∘ gaugeStripTrack ha hn hx hy false)

omit [Fact (2 < L)] in
private theorem ambient_seam_matrices_one {a b n m d : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1)
    (e : Joining (torusContiguousRectangle a b n 7) (torusContiguousRectangle (a + n) b m 7)) :
    K e.val = 1 := by
  obtain ⟨j,hj⟩ := (gaugeRectangleSeamEquiv (L := L) hn hm hx hy).surjective e
  rw [← hj, gaugeRectangleSeamEquiv_val]
  exact hK j

omit [Fact (2 < L)] in
private theorem insertedTrackImplementation_join {p d a b n m : ℕ} [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (σ : Sites (torusContiguousRectangle a b (n + m) 7) → Fin p)
    (M N : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ)
    (hK : ∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a + n) b m 7
    let eqU := gaugeRectangle_union (L := L) a b n m 7
    let σl := restrictNativePhysical (show R ⊆ torusContiguousRectangle a b (n+m) 7 from
      fun _ hv ↦ eqU ▸ Finset.mem_union_left S hv) σ
    let σr := restrictNativePhysical (show S ⊆ torusContiguousRectangle a b (n+m) 7 from
      fun _ hv ↦ eqU ▸ Finset.mem_union_right R hv) σ
    InsertedTrackImplementation ha hn (by omega) hy K A σl M →
    InsertedTrackImplementation (by omega) hm hx hy K A σr N →
    (∀ (θ : Boundary (R ∪ S) → Fin d) (μ : Joining R S → Fin d),
      ¬ (∀ j, j ∉ Set.range gateTrackRow → μ (gaugeRectangleSeamEquiv hn hm hx hy j) = 0) →
      graphOpenInsertedRegion R (fun e ↦ K e.val) A (finiteGluingBoundary R S R 0 μ θ) σl = 0 ∨
      graphOpenInsertedRegion S (fun e ↦ K e.val) A (finiteGluingBoundary R S S 0 μ θ) σr = 0) →
    InsertedTrackImplementation ha (show 0 < n + m by omega) (show a + (n + m) < L by omega) hy K A σ (N * M) := by
  intro R S eqU σl σr hM hN hz θ hθ
  rw [← graphOpenInsertedRegion_transport eqU (fun e ↦ K e.val) A θ σ]
  let θ' : Boundary (R ∪ S) → Fin d := fun e ↦ θ ⟨e.val, eqU ▸ e.property⟩
  let σ' : Sites (R ∪ S) → Fin p := fun v ↦ σ ⟨v.val, eqU ▸ v.property⟩
  change graphOpenInsertedRegion (R ∪ S) (fun e ↦ K e.val) A θ' σ' = _
  exact graphOpenInsertedRegion_rectangle_track_product ha hn hm hx hy A M N (fun e ↦ K e.val)
    (ambient_seam_matrices_one hn hm hx hy K hK) θ' (fun e he ↦ hθ _ he) σ' hM hN (hz θ')

open Classical in
/-- The left strip, actual cut corridor, and right strip have the expected ordered product.
The same formula includes the coherent network when each cut matrix is the identity. -/
theorem nativeCore_insertedTrackProduct {p d a b n c m : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + (n + (c + 1)) + m < L)
    (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (hA : ∀ v ∈ torusContiguousRectangle (a+n) b (c+1) 7,
      A v = nativeCorridorTensor (show a+n+(c+1) ≤ L by omega) hy v)
    (cut : Fin 3 → Fin c)
    (hK : ∀ e, (¬ ∃ i, e = (nativeCorridorInternalBond (show a+n+(c+1) ≤ L by omega) hy i (cut i)).val) →
      K e = 1)
    (M N : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ)
    (hleftSeam : ∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1)
    (hrightSeam : ∀ j : Fin 7, K (gaugeRectangleSeamEdge a b (n + (c+1)) j) = 1) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a+n) b (c+1) 7
    let Q : Region (L := L) := torusContiguousRectangle (a+(n+(c+1))) b m 7
    let H : Region (L := L) := torusContiguousRectangle a b (n+(c+1)) 7
    let U : Region (L := L) := torusContiguousRectangle a b ((n+(c+1))+m) 7
    let hH : H ⊆ U := by
      intro v hv
      change v ∈ torusContiguousRectangle a b ((n+(c+1))+m) 7
      rw [← gaugeRectangle_union]
      exact Finset.mem_union_left Q hv
    ∀ (σ : Sites U → Fin p),
    let σH := restrictNativePhysical hH σ
    let σR := restrictNativePhysical (show R ⊆ H from
      by intro v hv; change v ∈ torusContiguousRectangle a b (n+(c+1)) 7;
         rw [← gaugeRectangle_union]; exact Finset.mem_union_left S hv) σH
    let σS := restrictNativePhysical (show S ⊆ H from
      by intro v hv; change v ∈ torusContiguousRectangle a b (n+(c+1)) 7;
         rw [← gaugeRectangle_union]; exact Finset.mem_union_right R hv) σH
    let σQ := restrictNativePhysical (show Q ⊆ U from
      by intro v hv; change v ∈ torusContiguousRectangle a b ((n+(c+1))+m) 7;
         rw [← gaugeRectangle_union]; exact Finset.mem_union_right H hv) σ
    let C : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ := fun y x ↦
      if σS = (fun _ ↦ 0) then
        ∏ i : Fin 3, K (nativeCorridorInternalBond (show a+n+(c+1) ≤ L by omega) hy i (cut i)).val (y i) (x i)
      else 0
    InsertedTrackImplementation ha hn (by omega) hy K A σR M →
    InsertedTrackImplementation (by omega) hm hx hy K A σQ N →
    InsertedTrackImplementation ha (show 0 < (n+(c+1))+m by omega)
      (show a+((n+(c+1))+m)<L by omega) hy K A σ (N * (C * M)) := by
  classical
  intro R S Q H U hH σ σH σR σS σQ C hM hN
  have hC : InsertedTrackImplementation (show 0 < a+n by omega) (show 0 < c+1 by omega)
      (show a+n+(c+1)<L by omega) hy K A σS C := by
    intro θ hθ
    have ht (e : Boundary S) (he : ¬ ∃ east i, gaugeStripTrack (show 0 < a+n by omega)
        (show 0 < c+1 by omega) (show a+n+(c+1)<L by omega) hy east i = e) : θ e = 0 :=
      hθ e (fun ⟨east,i,hi⟩ ↦ he ⟨east,i,Subtype.ext hi⟩)
    rw [graphOpenInsertedRegion_congr_site S _ _ _ hA, graphOpenInsertedRegion_nativeCorridor
      (by omega) (show a+n+(c+1)<L by omega) hy h₇ θ ht σS cut (fun e ↦ K e.val)]
    · rfl
    · intro e he
      exact hK _ (fun ⟨i,hi⟩ ↦ he ⟨i,Subtype.ext hi⟩)
  have hMC : InsertedTrackImplementation ha (show 0 < n+(c+1) by omega)
      (show a+(n+(c+1))<L by omega) hy K A σH (C * M) := by
    apply insertedTrackImplementation_join ha hn (show 0 < c+1 by omega)
      (show a+n+(c+1)<L by omega) hy K A σH M C hleftSeam hM hC
    intro θ μ hμ
    right
    rw [graphOpenInsertedRegion_congr_site S _ _ _ hA]
    exact nativeCorridor_open_kills_westSeam ha hn (show a+n+(c+1)<L by omega) hy h₇
      (fun e ↦ K e.val) θ σS μ hμ
  apply insertedTrackImplementation_join ha (show 0 < n+(c+1) by omega) hm hx hy K A σ (C * M) N hrightSeam hMC hN
  intro θ μ hμ
  left
  push Not at hμ
  obtain ⟨j,hj,hz⟩ := hμ
  let J := gaugeRectangleSeamEquiv (L := L) (show 0 < n+(c+1) by omega) hm hx hy j
  let e : Boundary H := ⟨J.val, (regionJoiningEdge_boundary H Q gaugeRectangle_disjoint J).1⟩
  refine nativeGateCorridor_open_off_east_track ha hn hm hx hy h₇ A K hA hleftSeam j hj _ σH ?_
  rw [show finiteGluingBoundary H Q H 0 μ θ e = μ J from finiteGluingBoundary_eq_of_seam μ θ e J rfl]
  exact hz

end PEPSProofs.GaugeGrouping

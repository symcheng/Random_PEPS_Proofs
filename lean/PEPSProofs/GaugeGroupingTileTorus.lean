import PEPSProofs.GaugeGroupingTileTensors
import TNLean.PEPS.TorusCommonTensorCoordinates
import TNLean.PEPS.GraphOpenRegionContraction

/-! The checked gate tile uses the native ports of a sufficiently large square torus. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem injective_tileCoordinate {n : ℕ} (hn : n ≤ L) (a : ZMod L) :
    Function.Injective (fun x : Fin n ↦ a + (x.val : ZMod L)) := by
  intro i j h
  have hij : (i.val : ZMod L) = (j.val : ZMod L) := add_left_cancel h
  have he := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hn), ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] at he
  exact Fin.ext he

/-- The 6-by-7 gate tile as a site set of the torus. -/
def gateTileTorusSite (hL : 8 ≤ L) (a b : ZMod L) : GateTileSite ↪ TorusVertex L L where
  toFun x := (a + (x.1.val : ZMod L), b + (x.2.val : ZMod L))
  inj' := by
    intro x y h
    have hx := injective_tileCoordinate (n := 6) (by omega) a (congrArg Prod.fst h)
    have hy := injective_tileCoordinate (n := 7) (by omega) b (congrArg Prod.snd h)
    exact Prod.ext hx hy

private def gateTileTorusEdgeOrigins (a b : ZMod L) :
    GateTileEdge → TorusVertex L L ⊕ TorusVertex L L
  | .inl (x,y) => .inl (a + (x.val : ZMod L) - 1, b + (y.val : ZMod L))
  | .inr (x,y) => .inr (a + (x.val : ZMod L), b + (y.val : ZMod L) - 1)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem gateTileTorusEdgeOrigins_injective (hL : 8 ≤ L) (a b : ZMod L) :
    Function.Injective (gateTileTorusEdgeOrigins a b) := by
  intro e f hef
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> rcases f with ⟨u,v⟩ | ⟨u,v⟩
  · have h := Sum.inl.inj hef
    have hx : a + (x.val : ZMod L) = a + (u.val : ZMod L) :=
      sub_left_inj.mp (congrArg Prod.fst h)
    have hy : b + (y.val : ZMod L) = b + (v.val : ZMod L) := congrArg Prod.snd h
    have hxu := injective_tileCoordinate (n := 7) (by omega) a hx
    have hyv := injective_tileCoordinate (n := 7) (by omega) b hy
    exact congrArg Sum.inl (Prod.ext hxu hyv)
  · cases hef
  · cases hef
  · have h := Sum.inr.inj hef
    have hx : a + (x.val : ZMod L) = a + (u.val : ZMod L) := congrArg Prod.fst h
    have hy : b + (y.val : ZMod L) = b + (v.val : ZMod L) :=
      sub_left_inj.mp (congrArg Prod.snd h)
    have hxu := injective_tileCoordinate (n := 6) (by omega) a hx
    have hyv := injective_tileCoordinate (n := 8) hL b hy
    exact congrArg Sum.inr (Prod.ext hxu hyv)

/-- The tile's virtual edges, including its exposed ports, are actual distinct bonds. -/
noncomputable def gateTileTorusEdge (hL : 8 ≤ L) (a b : ZMod L) : GateTileEdge ↪ Edge (torusGraph L L) :=
  (⟨gateTileTorusEdgeOrigins a b, gateTileTorusEdgeOrigins_injective hL a b⟩ :
    GateTileEdge ↪ TorusVertex L L ⊕ TorusVertex L L).trans torusEdgeEquiv.toEmbedding

private def nativePort : Fin 4 ≃ Fin 4 where
  toFun := ![3, 2, 0, 1]
  invFun := ![2, 3, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The four checked local ports agree with TNLean's four native incident legs. -/
theorem gateTileTorusEdge_ports (hL : 8 ≤ L) (a b : ZMod L) (s : GateTileSite) (i : Fin 4) :
    gateTileTorusEdge hL a b (gateTilePortEdge s i) =
      (torusIncidentLeg (gateTileTorusSite hL a b s) (nativePort i)).val := by
  fin_cases i
  · rfl
  · rfl
  · change torusUpEdge (a + (s.1.val : ZMod L), b + ((s.2.val + 1 : ℕ) : ZMod L) - 1) =
      torusUpEdge (a + (s.1.val : ZMod L), b + (s.2.val : ZMod L))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  · change torusRightEdge (a + ((s.1.val + 1 : ℕ) : ZMod L) - 1, b + (s.2.val : ZMod L)) =
      torusRightEdge (a + (s.1.val : ZMod L), b + (s.2.val : ZMod L))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

private theorem exists_gateTilePortEdge (e : GateTileEdge) :
    ∃ s i, gateTilePortEdge s i = e := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · exact ⟨(5,y), 3, rfl⟩
    · exact ⟨(j,y), 0, rfl⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) y
    · exact ⟨(x,6), 2, rfl⟩
    · exact ⟨(x,j), 1, rfl⟩

/-- The finite region occupied by the checked gate tile. -/
def gateTileTorusRegion (hL : 8 ≤ L) (a b : ZMod L) : Finset (TorusVertex L L) :=
  Finset.univ.map (gateTileTorusSite hL a b)

private theorem nativeGateTileEdge_incident (hL : 8 ≤ L) (a b : ZMod L) (e : GateTileEdge) :
    IsRegionIncidentEdge (gateTileTorusRegion hL a b) (gateTileTorusEdge hL a b e) := by
  obtain ⟨s, i, rfl⟩ := exists_gateTilePortEdge e
  rw [gateTileTorusEdge_ports]
  let v := gateTileTorusSite hL a b s
  let f := torusIncidentLeg v (nativePort i)
  have hv : v ∈ gateTileTorusRegion hL a b :=
    Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
  exact f.property.elim (fun h ↦ Or.inl (h.symm ▸ hv)) (fun h ↦ Or.inr (h.symm ▸ hv))

/-- The native incident edges of a gate tile are exactly its open and internal edges. -/
noncomputable def gateTileTorusIncidentEquiv (hL : 8 ≤ L) (a b : ZMod L) :
    GateTileEdge ≃ {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gateTileTorusRegion hL a b) e} :=
  Equiv.ofBijective (fun e ↦ ⟨gateTileTorusEdge hL a b e, nativeGateTileEdge_incident hL a b e⟩) <| by
    constructor
    · intro e f h
      exact (gateTileTorusEdge hL a b).injective (congrArg Subtype.val h)
    · intro e
      have htouch : ∃ v ∈ gateTileTorusRegion hL a b, e.1.1.1 = v ∨ e.1.1.2 = v :=
        e.property.elim (fun h ↦ ⟨_, h, Or.inl rfl⟩) (fun h ↦ ⟨_, h, Or.inr rfl⟩)
      obtain ⟨v, hv, hvinc⟩ := htouch
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hv
      let f : IncidentEdge (torusGraph L L) (gateTileTorusSite hL a b s) := ⟨e.val, hvinc⟩
      obtain ⟨i, hi⟩ := (torusIncidentLegEquiv (gateTileTorusSite hL a b s)).surjective f
      refine ⟨gateTilePortEdge s (nativePort.symm i), Subtype.ext ?_⟩
      change gateTileTorusEdge hL a b (gateTilePortEdge s (nativePort.symm i)) = e.val
      rw [gateTileTorusEdge_ports, nativePort.apply_symm_apply]
      exact congrArg Subtype.val hi

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem tileCoordinate_before_ne {n : ℕ} (hn : n + 1 ≤ L) (a : ZMod L) (i : Fin n) :
    a + (i.val : ZMod L) ≠ a - 1 := by
  intro h
  have he : a + (((i.val + 1 : ℕ) : ZMod L)) = a := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h, sub_add_cancel]
  have hm : ((i.val + 1 : ℕ) : ZMod L) = 0 := add_left_cancel (he.trans (add_zero a).symm)
  have hv := congrArg ZMod.val hm
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem gateTileSite_mem_horizontal (hL : 8 ≤ L) (a b : ZMod L) (x : Fin 7) (y : Fin 7) :
    (a + (x.val : ZMod L), b + (y.val : ZMod L)) ∈ gateTileTorusRegion hL a b ↔ x.val < 6 := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp h
    have he : s.1.castSucc = x := injective_tileCoordinate (n := 7) (by omega) a (congrArg Prod.fst hs)
    have hv := congrArg Fin.val he
    exact hv ▸ s.1.isLt
  · intro hx
    exact Finset.mem_map.mpr ⟨(⟨x.val, hx⟩, y), Finset.mem_univ _, rfl⟩

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem gateTileSite_mem_vertical (hL : 8 ≤ L) (a b : ZMod L) (x : Fin 6) (y : Fin 8) :
    (a + (x.val : ZMod L), b + (y.val : ZMod L)) ∈ gateTileTorusRegion hL a b ↔ y.val < 7 := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp h
    have he : s.2.castSucc = y := injective_tileCoordinate (n := 8) hL b (congrArg Prod.snd hs)
    have hv := congrArg Fin.val he
    exact hv ▸ s.2.isLt
  · intro hy
    exact Finset.mem_map.mpr ⟨(x, ⟨y.val, hy⟩), Finset.mem_univ _, rfl⟩

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem gateTileSite_mem_horizontal_before (hL : 8 ≤ L) (a b : ZMod L) (x y : Fin 7) :
    (a + (x.val : ZMod L) - 1, b + (y.val : ZMod L)) ∈ gateTileTorusRegion hL a b ↔ 0 < x.val := by
  by_cases hx : 0 < x.val
  · have hxs : x.val - 1 + 1 = x.val := Nat.sub_add_cancel hx
    have he : a + (x.val : ZMod L) - 1 = a + ((x.val - 1 : ℕ) : ZMod L) := calc
      _ = a + ((x.val - 1 + 1 : ℕ) : ZMod L) - 1 :=
        congrArg (fun n : ℕ ↦ a + (n : ZMod L) - 1) hxs.symm
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
    apply iff_of_true _ hx
    rw [he]
    let s : GateTileSite := (⟨x.val - 1, by omega⟩, y)
    exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
  · have hzero : x.val = 0 := by omega
    apply iff_of_false _ hx
    rw [hzero, Nat.cast_zero, add_zero]
    intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp h
    exact tileCoordinate_before_ne (n := 6) (by omega) a s.1 (congrArg Prod.fst hs)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem gateTileSite_mem_vertical_before (hL : 8 ≤ L) (a b : ZMod L) (x : Fin 6) (y : Fin 8) :
    (a + (x.val : ZMod L), b + (y.val : ZMod L) - 1) ∈ gateTileTorusRegion hL a b ↔ 0 < y.val := by
  by_cases hy : 0 < y.val
  · have hys : y.val - 1 + 1 = y.val := Nat.sub_add_cancel hy
    have he : b + (y.val : ZMod L) - 1 = b + ((y.val - 1 : ℕ) : ZMod L) := calc
      _ = b + ((y.val - 1 + 1 : ℕ) : ZMod L) - 1 :=
        congrArg (fun n : ℕ ↦ b + (n : ZMod L) - 1) hys.symm
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
    apply iff_of_true _ hy
    rw [he]
    let s : GateTileSite := (x, ⟨y.val - 1, by omega⟩)
    exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
  · have hzero : y.val = 0 := by omega
    apply iff_of_false _ hy
    rw [hzero, Nat.cast_zero, add_zero]
    intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp h
    exact tileCoordinate_before_ne (n := 7) hL b s.2 (congrArg Prod.snd hs)

/-- An external horizontal label has column 0 or 6, and an external vertical
label has row 0 or 7. -/
def gateTileIsBoundary : GateTileEdge → Prop
  | .inl (x,_) => x.val = 0 ∨ x.val = 6
  | .inr (_,y) => y.val = 0 ∨ y.val = 7

theorem gateTileTorusEdge_boundary_iff (hL : 8 ≤ L) (a b : ZMod L) (e : GateTileEdge) :
    IsRegionBoundaryEdge (gateTileTorusRegion hL a b) (gateTileTorusEdge hL a b e) ↔
      gateTileIsBoundary e := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · let x₀ := a + (x.val : ZMod L) - 1
    let y₀ := b + (y.val : ZMod L)
    change IsRegionBoundaryEdge (gateTileTorusRegion hL a b) (torusRightEdge (x₀,y₀)) ↔ _
    have hleft : (x₀,y₀) ∈ gateTileTorusRegion hL a b ↔ 0 < x.val :=
      gateTileSite_mem_horizontal_before hL a b x y
    have hright : (x₀ + 1,y₀) ∈ gateTileTorusRegion hL a b ↔ x.val < 6 := by
      dsimp [x₀, y₀]
      simpa only [sub_add_cancel] using gateTileSite_mem_horizontal hL a b x y
    rcases Edge.ofAdj_endpoints (torusGraph_adj_right x₀ y₀) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    all_goals
      simp only [IsRegionBoundaryEdge, torusRightEdge] at *
      simp only [h₁, h₂, hleft, hright, gateTileIsBoundary]
      omega
  · let x₀ := a + (x.val : ZMod L)
    let y₀ := b + (y.val : ZMod L) - 1
    change IsRegionBoundaryEdge (gateTileTorusRegion hL a b) (torusUpEdge (x₀,y₀)) ↔ _
    have hdown : (x₀,y₀) ∈ gateTileTorusRegion hL a b ↔ 0 < y.val :=
      gateTileSite_mem_vertical_before hL a b x y
    have hup : (x₀,y₀ + 1) ∈ gateTileTorusRegion hL a b ↔ y.val < 7 := by
      dsimp [x₀, y₀]
      simpa only [sub_add_cancel] using gateTileSite_mem_vertical hL a b x y
    rcases Edge.ofAdj_endpoints (torusGraph_adj_up x₀ y₀) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    all_goals
      simp only [IsRegionBoundaryEdge, torusUpEdge] at *
      simp only [h₁, h₂, hdown, hup, gateTileIsBoundary]
      omega

instance (e : GateTileEdge) : Decidable (gateTileIsBoundary e) := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> unfold gateTileIsBoundary <;> infer_instance

private theorem gateTileAnchor_isBoundary (upper : Bool) (r : GateTileRoute) :
    gateTileIsBoundary (gateTileAnchor upper r) := by cases upper <;> cases r <;> decide

private theorem gateTileIdleExit_isBoundary (upper : Bool) :
    gateTileIsBoundary (gateTileIdleExit upper) := by cases upper <;> decide

set_option maxRecDepth 4000 in
theorem gateTile_activeBoundary (upper : Bool) :
    ((Finset.univ : Finset GateTileEdge).filter gateTileIsBoundary) ∩ gateTileActiveEdges upper =
      insert (gateTileIdleExit upper) (gateTileRouteList.toFinset.image (gateTileAnchor upper)) := by
  cases upper <;> decide

/-- All exterior legs of the tile are fixed to the track data or to zero. -/
noncomputable def gateTileBoundaryLabel {d : ℕ} [NeZero d] (upper : Bool)
    (input output : (Fin d × Fin d) × Fin d) (e : GateTileEdge) : Fin d :=
  if e = gateTileIdleExit upper then output.2
  else gateTileAssignment upper (gateTileRouteValue input output) e

private theorem gateTileBoundaryLabel_iff {d : ℕ} [NeZero d] (upper : Bool)
    (input output : (Fin d × Fin d) × Fin d) {a : GateTileEdge → Fin d}
    (ha : gateTileValid upper a) :
    (∀ e, gateTileIsBoundary e → a e = gateTileBoundaryLabel upper input output e) ↔
      gateTileBoundaryConsistent upper input output a := by
  constructor
  · intro h
    constructor
    · intro r
      have he := h _ (gateTileAnchor_isBoundary upper r)
      simpa [gateTileBoundaryLabel, gateTileAnchor_ne_idleExit,
        gateTileAssignment_on_route upper (gateTileRouteValue input output) r (gateTileAnchor_mem upper r)] using he
    · simpa [gateTileBoundaryLabel] using h _ (gateTileIdleExit_isBoundary upper)
  · intro h e he
    by_cases hact : e ∈ gateTileActiveEdges upper
    · have hh : e ∈ ((Finset.univ : Finset GateTileEdge).filter gateTileIsBoundary) ∩
          gateTileActiveEdges upper :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hact⟩
      rw [gateTile_activeBoundary] at hh
      rcases Finset.mem_insert.mp hh with rfl | hr
      · simpa [gateTileBoundaryLabel] using h.2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr
        simpa [gateTileBoundaryLabel, gateTileAnchor_ne_idleExit,
          gateTileAssignment_on_route upper (gateTileRouteValue input output) r
            (gateTileAnchor_mem upper r)] using h.1 r
    · have hn : e ≠ gateTileIdleExit upper := by
        intro he'
        apply hact
        rw [he', gateTileActiveEdges, List.mem_toFinset, List.mem_flatMap]
        refine ⟨.idle, by decide, gateTileIdleExit_mem upper⟩
      rw [gateTileBoundaryLabel, ite_eq_right hn, gateTileAssignment_unused _ _ hact]
      exact Fin.ext (ha.1 e hact)

private noncomputable def gateTileTorusSiteEquiv (hL : 8 ≤ L) (a b : ZMod L) :
    GateTileSite ≃ {v : TorusVertex L L // v ∈ gateTileTorusRegion hL a b} :=
  Equiv.ofBijective (fun s ↦ ⟨gateTileTorusSite hL a b s,
    Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩) <| by
    constructor
    · intro s t h
      exact (gateTileTorusSite hL a b).injective (congrArg Subtype.val h)
    · intro v
      obtain ⟨s, _, hs⟩ := Finset.mem_map.mp v.property
      exact ⟨s, Subtype.ext hs⟩

open Classical in
/-- The gate tile supplied as native site tensors. -/
noncomputable def nativeGateTileTensor {p d : ℕ} (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (s : Fin p) : ℂ :=
  if hv : v ∈ gateTileTorusRegion hL a b then
    gateTileTensor upper G ((gateTileTorusSiteEquiv hL a b).symm ⟨v,hv⟩) s
      (fun i ↦ x (torusIncidentLeg v (nativePort i)))
  else 0

/-- Open native boundary values associated to the six track labels. -/
noncomputable def nativeGateTileBoundary {d : ℕ} [NeZero d] (hL : 8 ≤ L)
    (a b : ZMod L) (upper : Bool) (input output : (Fin d × Fin d) × Fin d) :
    {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} → Fin d :=
  fun e ↦ gateTileBoundaryLabel upper input output
    ((gateTileTorusIncidentEquiv hL a b).symm
      ⟨e.val, isRegionBoundaryEdge_touches (gateTileTorusRegion hL a b) e.property⟩)

/-- The label of any exposed tile edge read in native port coordinates. -/
@[simp] theorem nativeGateTileBoundary_apply {d : ℕ} [NeZero d] (hL : 8 ≤ L)
    (a b : ZMod L) (upper : Bool) (input output : (Fin d × Fin d) × Fin d)
    (e : GateTileEdge) (he : gateTileIsBoundary e) :
    nativeGateTileBoundary hL a b upper input output
      ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩ =
      gateTileBoundaryLabel upper input output e := by
  unfold nativeGateTileBoundary
  rw [show (⟨gateTileTorusEdge hL a b e, _⟩ :
      {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gateTileTorusRegion hL a b) e}) =
      gateTileTorusIncidentEquiv hL a b e from Subtype.ext rfl,
    Equiv.symm_apply_apply]

open scoped BigOperators in
/-- Reindex any open native boundary data into the literal grid's ports. -/
theorem nativeGateTile_openRegion_sum {p d : ℕ} [NeZero p]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} → Fin d) :
    graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper G)
      (gateTileTorusRegion hL a b) θ (fun _ ↦ 0) =
      ∑ η : GateTileEdge → Fin d,
        if ∀ e (he : gateTileIsBoundary e),
          η e = θ ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩
        then ∏ v, gateTileTensor upper G v (0 : Fin p) (η ∘ gateTilePortEdge v)
        else 0 := by
  classical
  let R := gateTileTorusRegion hL a b
  let E := gateTileTorusIncidentEquiv hL a b
  let S := gateTileTorusSiteEquiv hL a b
  let E' := E.arrowCongr (Equiv.refl (Fin d))
  unfold graphOpenRegionNetwork
  rw [← E'.sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hb :
      (fun e : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e} ↦
        E' η ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩) = θ ↔
        ∀ e (he : gateTileIsBoundary e),
          η e = θ ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩ := by
    constructor
    · intro h e he
      let be : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e} :=
        ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩
      have hre : E.symm ⟨be.val, isRegionBoundaryEdge_touches R be.property⟩ = e :=
        E.symm_apply_apply e
      have hr := congrFun h be
      change η (E.symm ⟨be.val, isRegionBoundaryEdge_touches R be.property⟩) = θ be at hr
      rwa [hre] at hr
    · intro h
      funext be
      let e := E.symm ⟨be.val, isRegionBoundaryEdge_touches R be.property⟩
      have heq : gateTileTorusEdge hL a b e = be.val :=
        congrArg Subtype.val (E.apply_symm_apply ⟨be.val, isRegionBoundaryEdge_touches R be.property⟩)
      have he : gateTileIsBoundary e := (gateTileTorusEdge_boundary_iff hL a b e).1 (heq ▸ be.property)
      exact (h e he).trans (congrArg θ (Subtype.ext heq))
  have hp :
      (∏ v : {v : TorusVertex L L // v ∈ R},
        nativeGateTileTensor hL a b upper G v.val (fun i ↦
          E' η ⟨i.val, isRegionIncidentEdge_of_regionVertex R v i⟩) (0 : Fin p)) =
      ∏ v, gateTileTensor upper G v (0 : Fin p) (η ∘ gateTilePortEdge v) := by
    symm
    refine Fintype.prod_equiv S _ _ fun s ↦ ?_
    unfold nativeGateTileTensor
    rw [dite_eq_left (S s).property, S.symm_apply_apply]
    congr 1
    funext i
    let ie := torusIncidentLeg (S s).val (nativePort i)
    have hE : E (gateTilePortEdge s i) =
        ⟨ie.val, isRegionIncidentEdge_of_regionVertex R (S s) ie⟩ :=
      Subtype.ext (gateTileTorusEdge_ports hL a b s i)
    change η (gateTilePortEdge s i) =
      η (E.symm ⟨ie.val, isRegionIncidentEdge_of_regionVertex R (S s) ie⟩)
    rw [← hE, E.symm_apply_apply]
  rw [hp]
  by_cases h : (fun e : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e} ↦
    E' η ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩) = θ
  · rw [ite_eq_left h, ite_eq_left (hb.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hb.mpr h'))]

open scoped BigOperators in
/-- Every nonzero boundary label on an unused port kills the native contraction. -/
theorem nativeGateTile_openRegion_zero_of_inactive {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} → Fin d)
    (e : GateTileEdge) (he : gateTileIsBoundary e) (hn : e ∉ gateTileActiveEdges upper)
    (hθ : θ ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩ ≠ 0) :
    graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper G)
      (gateTileTorusRegion hL a b) θ (fun _ ↦ 0) = 0 := by
  classical
  rw [nativeGateTile_openRegion_sum]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  split
  · next h =>
    have hbad : ¬ gateTileValid upper η := by
      intro hv
      exact hθ ((h e he).symm.trans (Fin.ext (hv.1 e hn)))
    simp [gateTileTensor_product, hbad]
  · rfl

open scoped BigOperators in
/-- The literal tile contraction equals the open contraction with native torus
ports, including the prescribed exterior labels and unused legs. -/
theorem nativeGateTile_openRegion_eq {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (input output : (Fin d × Fin d) × Fin d) :
    graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper G)
      (gateTileTorusRegion hL a b) (nativeGateTileBoundary hL a b upper input output) (fun _ ↦ 0) =
      gateTileContraction (p := p) upper G input output := by
  classical
  rw [nativeGateTile_openRegion_sum]
  unfold gateTileContraction
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hcon : (∀ e (he : gateTileIsBoundary e),
      η e = nativeGateTileBoundary hL a b upper input output
        ⟨gateTileTorusEdge hL a b e, (gateTileTorusEdge_boundary_iff hL a b e).2 he⟩) ↔
      (∀ e, gateTileIsBoundary e → η e = gateTileBoundaryLabel upper input output e) := by
    constructor
    · intro h e he
      exact (h e he).trans (nativeGateTileBoundary_apply hL a b upper input output e he)
    · intro h e he
      exact (h e he).trans (nativeGateTileBoundary_apply hL a b upper input output e he).symm
  by_cases hv : gateTileValid upper η
  · have hb := gateTileBoundaryLabel_iff upper input output hv
    by_cases h : gateTileBoundaryConsistent upper input output η
    · rw [ite_eq_left (hcon.mpr (hb.mpr h)), ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h (hb.mp (hcon.mp h'))), ite_eq_right h]
  · simp [gateTileTensor_product, hv]

/-- One actual square-torus tile implements its two-wire gate on the three tracks. -/
theorem nativeGateTile_openRegion (hL : 8 ≤ L) {p d : ℕ} [NeZero p] [NeZero d]
    (a b : ZMod L) (upper : Bool) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (input output : (Fin d × Fin d) × Fin d) :
    graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper G)
      (gateTileTorusRegion hL a b) (nativeGateTileBoundary hL a b upper input output) (fun _ ↦ 0) =
      if input.2 = output.2 then G output.1 input.1 else 0 := by
  rw [nativeGateTile_openRegion_eq, gateTileContraction_eq]


/-- Only the center site reads the value of the placed gate matrix. -/
theorem nativeGateTileTensor_eq_of_ne_center {p d : ℕ}
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G H : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (v : TorusVertex L L) (hv : v ≠ gateTileTorusSite hL a b (gateTileCenter upper))
    (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    nativeGateTileTensor hL a b upper G v x σ =
      nativeGateTileTensor hL a b upper H v x σ := by
  classical
  unfold nativeGateTileTensor
  split
  · next h =>
    have hn : (gateTileTorusSiteEquiv hL a b).symm ⟨v,h⟩ ≠ gateTileCenter upper := by
      intro he
      apply hv
      exact (congrArg Subtype.val ((gateTileTorusSiteEquiv hL a b).apply_symm_apply ⟨v,h⟩)).symm.trans
        (congrArg (fun s ↦ ((gateTileTorusSiteEquiv hL a b) s).val) he)
    unfold gateTileTensor
    by_cases hσ : σ.val = 0 <;> simp_all
  · rfl

/-- A native gate tile contributes only in physical row zero. -/
theorem nativeGateTileTensor_zero_of_physical_ne {p d : ℕ} [NeZero p]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) (hσ : σ ≠ 0) :
    nativeGateTileTensor hL a b upper G v x σ = 0 := by
  unfold nativeGateTileTensor
  split
  · unfold gateTileTensor
    have hzero : (0 : Fin p).val = 0 := Fin.val_zero p
    have hh : σ.val ≠ 0 := fun he ↦ hσ (Fin.ext (he.trans hzero.symm))
    exact ite_eq_left hh
  · rfl

end PEPSProofs.GaugeGrouping

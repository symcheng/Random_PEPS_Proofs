import PEPSProofs.GaugeGroupingTile
import QICLean.Analysis.UnitaryHaar

/-! Four-leg tensors and identity constraints for a single square-grid gate tile. -/

open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- The edge grid includes the two open sides of each axis. -/
abbrev GateTileEdge := (Fin 7 × Fin 7) ⊕ (Fin 6 × Fin 8)

/-- Ports are west, south, north, east in that order. -/
def gateTilePortEdge (site : GateTileSite) : Fin 4 → GateTileEdge :=
  ![Sum.inl (site.1.castSucc, site.2), Sum.inr (site.1, site.2.castSucc),
    Sum.inr (site.1, site.2.succ), Sum.inl (site.1.succ, site.2)]

private abbrev he (x y : Fin 7) : GateTileEdge := Sum.inl (x,y)
private abbrev ve (x : Fin 6) (y : Fin 8) : GateTileEdge := Sum.inr (x,y)

/-- The virtual edges on each routed leg, including the external labels when present. -/
def gateTileRouteEdges : Bool → GateTileRoute → List GateTileEdge
  | false, .upperInput => [he 0 3, he 1 3, ve 1 3, ve 1 2, he 2 1]
  | false, .lowerInput => [he 0 0, he 1 0, he 2 0, ve 2 1]
  | false, .upperOutput => [ve 2 2, ve 2 3, he 3 3, he 4 3, he 5 3, he 6 3]
  | false, .lowerOutput => [he 3 1, ve 3 1, he 4 0, he 5 0, he 6 0]
  | false, .idle => [he 0 6, he 1 6, he 2 6, he 3 6, he 4 6, he 5 6, he 6 6]
  | true, .upperInput => [he 0 6, he 1 6, ve 1 6, ve 1 5, he 2 4]
  | true, .lowerInput => [he 0 3, he 1 3, he 2 3, ve 2 4]
  | true, .upperOutput => [ve 2 5, ve 2 6, he 3 6, he 4 6, he 5 6, he 6 6]
  | true, .lowerOutput => [he 3 4, ve 3 4, he 4 3, he 5 3, he 6 3]
  | true, .idle => [he 0 0, he 1 0, he 2 0, he 3 0, he 4 0, he 5 0, he 6 0]

def gateTileRouteList : List GateTileRoute :=
  [.upperInput, .lowerInput, .upperOutput, .lowerOutput, .idle]

theorem gateTileRouteList_nodup : gateTileRouteList.Nodup := by decide

theorem gateTileAllRouteEdges_nodup (upper : Bool) :
    (gateTileRouteList.flatMap (gateTileRouteEdges upper)).Nodup := by
  cases upper <;> decide

/-- All edges used by the five certified routes. Every other port is fixed to zero. -/
def gateTileActiveEdges (upper : Bool) : Finset GateTileEdge :=
  (gateTileRouteList.flatMap (gateTileRouteEdges upper)).toFinset

private def tileLocalCopy {d : ℕ} (upper : Bool) (site : GateTileSite)
    (label : Fin 4 → Fin d) : Prop :=
  (∀ i, gateTilePortEdge site i ∉ gateTileActiveEdges upper → (label i).val = 0) ∧
    (∀ i j, gateTilePortEdge site i ∈ gateTileActiveEdges upper →
      gateTilePortEdge site j ∈ gateTileActiveEdges upper → label i = label j)

open Classical in
/-- The vertex tensor is the two-wire gate at the central vertex, and a copy constraint
on every other vertex. Every physical index used by the gate tile is zero. -/
noncomputable def gateTileTensor {p d : ℕ} (upper : Bool) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (site : GateTileSite) (s : Fin p) (label : Fin 4 → Fin d) : ℂ :=
  if s.val ≠ 0 then 0
  else if site = gateTileCenter upper then G (label 2, label 3) (label 0, label 1)
  else if tileLocalCopy upper site label then 1 else 0

theorem norm_gateTileTensor_le_one {p d : ℕ} (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hG : G ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (site : GateTileSite) (s : Fin p) (label : Fin 4 → Fin d) :
    ‖gateTileTensor upper G site s label‖ ≤ 1 := by
  unfold gateTileTensor
  split
  · simp
  · split
    · exact Matrix.norm_apply_le_one_of_mem_unitaryGroup hG _ _
    · split <;> simp

private def pairedEdges (l : List GateTileEdge) : Finset (GateTileEdge × GateTileEdge) :=
  let f := (l.zip l.tail).toFinset
  f ∪ f.image Prod.swap

/-- Directed pairs of adjacent labels that carry the same wire index. -/
def gateTileRouteCopyPairs (upper : Bool) : Finset (GateTileEdge × GateTileEdge) :=
  gateTileRouteList.toFinset.biUnion fun r ↦ pairedEdges (gateTileRouteEdges upper r)

private def siteWirePairs (upper : Bool) (s : GateTileSite) : Finset (GateTileEdge × GateTileEdge) :=
  let u := (Finset.univ : Finset (Fin 4)).filter fun i ↦ gateTilePortEdge s i ∈ gateTileActiveEdges upper
  ((u ×ˢ u).filter fun ij ↦ ij.1 ≠ ij.2).image
    (fun ij ↦ (gateTilePortEdge s ij.1, gateTilePortEdge s ij.2))

private def vertexCopyPairs (upper : Bool) : Finset (GateTileEdge × GateTileEdge) :=
  ((Finset.univ : Finset GateTileSite).erase (gateTileCenter upper)).biUnion (siteWirePairs upper)

/-- Evaluating the literal vertex constraints yields precisely the copy pairs of the
five disjoint routes. There is no accidental extra wire crossing. -/
theorem gateTile_vertex_copyPairs (upper : Bool) :
    vertexCopyPairs upper = gateTileRouteCopyPairs upper := by
  cases upper <;> decide

private def siteUnusedEdges (upper : Bool) (s : GateTileSite) : Finset GateTileEdge :=
  ((Finset.univ : Finset (Fin 4)).filter fun i ↦ gateTilePortEdge s i ∉ gateTileActiveEdges upper).image
    (gateTilePortEdge s)

private def vertexUnusedEdges (upper : Bool) : Finset GateTileEdge :=
  ((Finset.univ : Finset GateTileSite).erase (gateTileCenter upper)).biUnion (siteUnusedEdges upper)

set_option maxRecDepth 4000 in
private theorem vertexUnusedEdges_eq (upper : Bool) :
    vertexUnusedEdges upper = SDiff.sdiff Finset.univ (gateTileActiveEdges upper) := by
  cases upper <;> decide

/-- Virtual edge assignments obeying the reference copy and unused-port constraints. -/
def gateTileValid {d : ℕ} (upper : Bool) (a : GateTileEdge → Fin d) : Prop :=
  (∀ e, e ∉ gateTileActiveEdges upper → (a e).val = 0) ∧
    (∀ e ∈ gateTileRouteCopyPairs upper, a e.1 = a e.2)

private theorem tileLocalCopy_iff_gateTileValid {d : ℕ} (upper : Bool) (a : GateTileEdge → Fin d) :
    (∀ v, v ≠ gateTileCenter upper → tileLocalCopy upper v (a ∘ gateTilePortEdge v)) ↔
      gateTileValid upper a := by
  classical
  constructor
  · intro h
    constructor
    · intro e he
      have hvu : e ∈ vertexUnusedEdges upper := by
        rw [vertexUnusedEdges_eq]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩
      obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp hvu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hve
      exact (h v (Finset.mem_erase.mp hv).1).1 i (Finset.mem_filter.mp hi).2
    · intro pair hpair
      rw [← gateTile_vertex_copyPairs] at hpair
      obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp hpair
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hve
      have hh := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      exact (h v (Finset.mem_erase.mp hv).1).2 i j
        (Finset.mem_filter.mp hh.1).2 (Finset.mem_filter.mp hh.2).2
  · intro h v hv
    refine ⟨fun i hi ↦ h.1 _ hi, fun i j hi hj ↦ ?_⟩
    by_cases he : i = j
    · simp [he]
    · apply h.2 (gateTilePortEdge v i, gateTilePortEdge v j)
      rw [← gateTile_vertex_copyPairs]
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, he⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

open Classical in
/-- The product of all site entries is the central gate entry on legal edge assignments. -/
theorem gateTileTensor_product {p d : ℕ} [NeZero p] (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : GateTileEdge → Fin d) :
    (∏ v, gateTileTensor upper G v (0 : Fin p) (a ∘ gateTilePortEdge v)) =
      if gateTileValid upper a then
        G (a (gateTilePortEdge (gateTileCenter upper) 2), a (gateTilePortEdge (gateTileCenter upper) 3))
          (a (gateTilePortEdge (gateTileCenter upper) 0), a (gateTilePortEdge (gateTileCenter upper) 1))
      else 0 := by
  let c := gateTileCenter upper
  let t (v : GateTileSite) := gateTileTensor upper G v (0 : Fin p) (a ∘ gateTilePortEdge v)
  change (∏ v, t v) = _
  rw [← Finset.prod_erase_mul _ t (Finset.mem_univ c)]
  have hc : t c = G (a (gateTilePortEdge c 2), a (gateTilePortEdge c 3))
      (a (gateTilePortEdge c 0), a (gateTilePortEdge c 1)) := by
    simp [t, gateTileTensor, c]
  rw [hc]
  by_cases h : gateTileValid upper a
  · rw [ite_eq_left h]
    have h₁ : ∏ v ∈ Finset.univ.erase c, t v = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hn := (Finset.mem_erase.mp hv).1
      have hlocal := (tileLocalCopy_iff_gateTileValid upper a).2 h v hn
      simp [t, gateTileTensor, c, hn, hlocal]
    rw [h₁, one_mul]
  · rw [ite_eq_right h]
    have hbad : ¬ ∀ v, v ≠ c → tileLocalCopy upper v (a ∘ gateTilePortEdge v) :=
      fun hh ↦ h ((tileLocalCopy_iff_gateTileValid upper a).1 hh)
    push Not at hbad
    obtain ⟨v, hv, hvbad⟩ := hbad
    have hzero : t v = 0 := by simp [t, gateTileTensor, c, hv, hvbad]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) hzero, zero_mul]

private theorem list_constant_of_zip_tail {α β : Type*} (f : α → β) (l : List α)
    (h : ∀ e ∈ l.zip l.tail, f e.1 = f e.2) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y := by
  induction l with
  | nil => simp
  | cons v l ih =>
    cases l with
    | nil => simp
    | cons w l =>
      have hvw : f v = f w := h (v,w) (by simp)
      have htail : ∀ e ∈ (w :: l).zip l, f e.1 = f e.2 := by
        intro e he
        exact h e (List.mem_cons_of_mem _ he)
      have hall x (hx : x ∈ v :: w :: l) : f x = f w := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hvw
        · exact ih htail x hx' w (by simp)
      exact fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm

private theorem all_gateTileRoutes_mem (r : GateTileRoute) : r ∈ gateTileRouteList := by
  cases r <;> decide

theorem gateTileValid_route_constant {d : ℕ} (upper : Bool) {a : GateTileEdge → Fin d}
    (h : gateTileValid upper a) (r : GateTileRoute) {i j : GateTileEdge}
    (hi : i ∈ gateTileRouteEdges upper r) (hj : j ∈ gateTileRouteEdges upper r) : a i = a j := by
  apply list_constant_of_zip_tail a (gateTileRouteEdges upper r) _ i hi j hj
  intro e he
  apply h.2 e
  refine Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr (all_gateTileRoutes_mem r), ?_⟩
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr he)

private theorem gateTileActiveEdges_mem_iff (upper : Bool) (e : GateTileEdge) :
    e ∈ gateTileActiveEdges upper ↔ ∃ r, e ∈ gateTileRouteEdges upper r := by
  simp [gateTileActiveEdges, all_gateTileRoutes_mem]

private theorem gateTileRouteEdges_disjoint (upper : Bool) (r s : GateTileRoute) (h : r ≠ s) :
    Disjoint (gateTileRouteEdges upper r).toFinset (gateTileRouteEdges upper s).toFinset := by
  cases upper <;> cases r <;> cases s <;> (try contradiction) <;> decide

open Classical in
/-- Turn a label per route into a complete edge assignment by fixing every unused edge to zero. -/
noncomputable def gateTileAssignment {d : ℕ} [NeZero d] (upper : Bool) (x : GateTileRoute → Fin d)
    (e : GateTileEdge) : Fin d :=
  if h : ∃ r, e ∈ gateTileRouteEdges upper r then x (Classical.choose h) else 0

theorem gateTileAssignment_on_route {d : ℕ} [NeZero d] (upper : Bool)
    (x : GateTileRoute → Fin d) (r : GateTileRoute) {e : GateTileEdge} (h : e ∈ gateTileRouteEdges upper r) :
    gateTileAssignment upper x e = x r := by
  have he : ∃ s, e ∈ gateTileRouteEdges upper s := ⟨r,h⟩
  rw [gateTileAssignment, dite_eq_left he]
  have hchoice : Classical.choose he = r := by
    by_contra hn
    exact (Finset.disjoint_left.mp (gateTileRouteEdges_disjoint _ _ _ hn))
      (List.mem_toFinset.mpr (Classical.choose_spec he)) (List.mem_toFinset.mpr h)
  rw [hchoice]

theorem gateTileAssignment_valid {d : ℕ} [NeZero d] (upper : Bool) (x : GateTileRoute → Fin d) :
    gateTileValid upper (gateTileAssignment upper x) := by
  constructor
  · intro e he
    rw [gateTileAssignment, dite_eq_right ((gateTileActiveEdges_mem_iff upper e).not.mp he)]
    rfl
  · intro e he
    obtain ⟨r, _, hm⟩ := Finset.mem_biUnion.mp he
    have he₁ : e.1 ∈ gateTileRouteEdges upper r ∧ e.2 ∈ gateTileRouteEdges upper r := by
      rw [pairedEdges, Finset.mem_union] at hm
      rcases e with ⟨a,b⟩
      rcases hm with hdir | hrev
      · exact ⟨(List.of_mem_zip (List.mem_toFinset.mp hdir)).1,
          List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp hdir)).2⟩
      · obtain ⟨⟨a',b'⟩, hdir, hh⟩ := Finset.mem_image.mp hrev
        cases hh
        exact ⟨List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp hdir)).2,
          (List.of_mem_zip (List.mem_toFinset.mp hdir)).1⟩
    rw [gateTileAssignment_on_route upper x r he₁.1, gateTileAssignment_on_route upper x r he₁.2]

theorem gateTileAssignment_eq_of_anchors {d : ℕ} [NeZero d] (upper : Bool)
    (x : GateTileRoute → Fin d) (anchor : GateTileRoute → GateTileEdge)
    (hm : ∀ r, anchor r ∈ gateTileRouteEdges upper r) {a : GateTileEdge → Fin d}
    (ha : gateTileValid upper a) (hx : ∀ r, a (anchor r) = x r) :
    a = gateTileAssignment upper x := by
  funext e
  by_cases hh : e ∈ gateTileActiveEdges upper
  · obtain ⟨r, hr⟩ := (gateTileActiveEdges_mem_iff upper e).mp hh
    rw [gateTileAssignment_on_route upper x r hr, ← hx r]
    exact gateTileValid_route_constant upper ha r hr (hm r)
  · rw [gateTileAssignment, dite_eq_right ((gateTileActiveEdges_mem_iff upper e).not.mp hh)]
    exact Fin.ext (ha.1 e hh)

/-- The externally exposed endpoint of each interacting route, and the left
endpoint of the independent idle route. -/
def gateTileAnchor : Bool → GateTileRoute → GateTileEdge
  | false, .upperInput => he 0 3
  | false, .lowerInput => he 0 0
  | false, .upperOutput => he 6 3
  | false, .lowerOutput => he 6 0
  | false, .idle => he 0 6
  | true, .upperInput => he 0 6
  | true, .lowerInput => he 0 3
  | true, .upperOutput => he 6 6
  | true, .lowerOutput => he 6 3
  | true, .idle => he 0 0

def gateTileIdleExit (upper : Bool) : GateTileEdge :=
  if upper then he 6 0 else he 6 6

theorem gateTileAnchor_mem (upper : Bool) (r : GateTileRoute) :
    gateTileAnchor upper r ∈ gateTileRouteEdges upper r := by
  cases upper <;> cases r <;> decide

theorem gateTileIdleExit_mem (upper : Bool) :
    gateTileIdleExit upper ∈ gateTileRouteEdges upper .idle := by
  cases upper <;> decide

private def gateTilePortRoute : Fin 4 → GateTileRoute :=
  ![.upperInput, .lowerInput, .upperOutput, .lowerOutput]

private theorem gateTileCenterPort_mem (upper : Bool) (port : Fin 4) :
    gateTilePortEdge (gateTileCenter upper) port ∈ gateTileRouteEdges upper (gateTilePortRoute port) := by
  cases upper <;> fin_cases port <;> decide

def gateTileRouteValue {d : ℕ} (input output : (Fin d × Fin d) × Fin d) :
    GateTileRoute → Fin d
  | .upperInput => input.1.1
  | .lowerInput => input.1.2
  | .upperOutput => output.1.1
  | .lowerOutput => output.1.2
  | .idle => input.2

def gateTileBoundaryConsistent {d : ℕ} (upper : Bool)
    (input output : (Fin d × Fin d) × Fin d) (a : GateTileEdge → Fin d) : Prop :=
  (∀ r, a (gateTileAnchor upper r) = gateTileRouteValue input output r) ∧
    a (gateTileIdleExit upper) = output.2

theorem gateTileAnchor_ne_idleExit (upper : Bool) (r : GateTileRoute) :
    gateTileAnchor upper r ≠ gateTileIdleExit upper := by
  cases upper <;> cases r <;> decide

theorem gateTileAssignment_unused {d : ℕ} [NeZero d] (upper : Bool)
    (x : GateTileRoute → Fin d) {e : GateTileEdge} (h : e ∉ gateTileActiveEdges upper) :
    gateTileAssignment upper x e = 0 := by
  rw [gateTileAssignment, dite_eq_right ((gateTileActiveEdges_mem_iff upper e).not.mp h)]

open Classical in
/-- The literal contraction over the tile's virtual edges with fixed track labels. -/
noncomputable def gateTileContraction {p d : ℕ} [NeZero p] (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (input output : (Fin d × Fin d) × Fin d) : ℂ :=
  ∑ a : GateTileEdge → Fin d, if gateTileBoundaryConsistent upper input output a then
    ∏ v, gateTileTensor upper G v (0 : Fin p) (a ∘ gateTilePortEdge v) else 0

open Classical in
/-- The actual tile contracts to its two-wire gate and the identity on the idle track. -/
theorem gateTileContraction_eq {p d : ℕ} [NeZero p] [NeZero d] (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (input output : (Fin d × Fin d) × Fin d) :
    gateTileContraction (p := p) upper G input output =
      if input.2 = output.2 then G output.1 input.1 else 0 := by
  let x := gateTileRouteValue input output
  let a := gateTileAssignment upper x
  have ha : gateTileValid upper a := gateTileAssignment_valid upper x
  have hanchor (r) : a (gateTileAnchor upper r) = x r :=
    gateTileAssignment_on_route upper x r (gateTileAnchor_mem upper r)
  have hexit : a (gateTileIdleExit upper) = input.2 :=
    gateTileAssignment_on_route upper x .idle (gateTileIdleExit_mem upper)
  have hport (i : Fin 4) : a (gateTilePortEdge (gateTileCenter upper) i) = x (gateTilePortRoute i) :=
    gateTileAssignment_on_route upper x (gateTilePortRoute i) (gateTileCenterPort_mem upper i)
  simp only [gateTileContraction, gateTileTensor_product]
  by_cases h : input.2 = output.2
  · rw [ite_eq_left h, Finset.sum_eq_single a]
    · have hb : gateTileBoundaryConsistent upper input output a := ⟨hanchor, hexit.trans h⟩
      simp only [ite_eq_left hb, ite_eq_left ha, hport]
      rfl
    · intro b _ hne
      split
      · rename_i hb
        have hnot : ¬gateTileValid upper b := fun hv ↦ hne
          (gateTileAssignment_eq_of_anchors upper x (gateTileAnchor upper)
            (gateTileAnchor_mem upper) hv hb.1)
        rw [ite_eq_right hnot]
      · rfl
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i hb
      have hnot : ¬gateTileValid upper b := by
        intro hv
        have he := gateTileAssignment_eq_of_anchors upper x (gateTileAnchor upper)
          (gateTileAnchor_mem upper) hv hb.1
        have heq := congrArg (fun c : GateTileEdge → Fin d ↦ c (gateTileIdleExit upper)) he
        exact h (hexit.symm.trans (heq.symm.trans hb.2))
      rw [ite_eq_right hnot]
    · rfl

end PEPSProofs.GaugeGrouping

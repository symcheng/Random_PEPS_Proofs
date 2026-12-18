import QICLean.ManyBody.Sites.Lattice.Square
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! A rooted low-degree peeling lemma for the contour estimates. The
proof works directly with a component separated by a cut vertex. -/

namespace PEPSProofs.ReadoutBorn

open SimpleGraph

variable {V : Type*} [DecidableEq V]

private def restrictedGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

omit [DecidableEq V] in
private theorem restrictedGraph_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    restrictedGraph G S ≤ restrictedGraph G T :=
  fun _ _ ⟨ha, hx, hy⟩ ↦ ⟨ha, h hx, h hy⟩

/-- A finite connected support with a specified vertex. -/
def RootConnected (G : SimpleGraph V) (S : Finset V) (root : V) : Prop :=
  root ∈ S ∧ ∀ v ∈ S, (restrictedGraph G S).Reachable root v

omit [DecidableEq V] in
private theorem RootConnected.changeRoot {G : SimpleGraph V} {S : Finset V} {r x : V}
    (hS : RootConnected G S r) (hx : x ∈ S) : RootConnected G S x :=
  ⟨hx, fun w hw ↦ (hS.2 x hx).symm.trans (hS.2 w hw)⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree internal to a finite support. -/
def supportDegree (S : Finset V) (x : V) : ℕ := (S.filter (G.Adj x)).card

/-- Every finite induced subgraph with at least two vertices has two
distinct vertices of degree at most two. -/
def HasTwoLowDegrees : Prop :=
  ∀ (S : Finset V), 2 ≤ S.card →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ supportDegree G S x ≤ 2 ∧ supportDegree G S y ≤ 2

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem peel_component_reachable {S T : Finset V} {a x y : V}
    (hy : (restrictedGraph G T).Reachable a y) (hx : (restrictedGraph G T).Reachable a x)
    (h_mem : ∀ z ∈ T, (restrictedGraph G T).Reachable a z → z ∈ S) :
    (restrictedGraph G S).Reachable x y := by
  have hxy := hx.symm.trans hy
  clear hy
  rw [reachable_eq_reflTransGen] at hxy ⊢
  induction hxy with
  | refl => exact .refl
  | @tail b c hpath hadj ih =>
    obtain ⟨hbc, hb, hc⟩ := hadj
    have hReach : (restrictedGraph G T).Reachable a b := hx.trans (by rw [reachable_eq_reflTransGen]; exact hpath)
    have e : (restrictedGraph G T).Adj b c := ⟨hbc, hb, hc⟩
    exact ih.tail ⟨hbc, h_mem _ hb hReach, h_mem _ hc (hReach.trans e.reachable)⟩

omit [DecidableRel G.Adj] in
private theorem reach_outside_component {S C : Finset V} {x y : V}
    (hxy : (restrictedGraph G S).Reachable x y) (hy : y ∉ C)
    (h_closed : ∀ {a b}, a ∈ C → b ∈ S → G.Adj a b → b ≠ x → b ∈ C) :
    (restrictedGraph G (S \ C)).Reachable x y := by
  rw [reachable_eq_reflTransGen] at hxy ⊢
  induction hxy with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨hab, ha, hb⟩ := hab
    by_cases heq : b = x
    · subst b
      exact .refl
    · have ha' : a ∉ C := fun haC ↦ hy (h_closed haC hb hab heq)
      exact (ih ha').tail ⟨hab, Finset.mem_sdiff.mpr ⟨ha, ha'⟩, Finset.mem_sdiff.mpr ⟨hb, hy⟩⟩

omit [DecidableRel G.Adj] in
private theorem root_adjacent_to_component {S C : Finset V} {x y : V}
    (hx : x ∉ C) (hxy : (restrictedGraph G S).Reachable x y) (hy : y ∈ C)
    (h_closed : ∀ {a b}, a ∈ C → b ∈ S → G.Adj a b → b ≠ x → b ∈ C) :
    ∃ z ∈ C, G.Adj x z := by
  rw [reachable_eq_reflTransGen] at hxy
  induction hxy with
  | refl => exact (hx hy).elim
  | @tail a b _ hab ih =>
    obtain ⟨hab, ha, _⟩ := hab
    by_cases heq : a = x
    · subst a
      exact ⟨b, hy, hab⟩
    · exact ih (h_closed hy ha hab.symm heq)

set_option maxHeartbeats 900000 in
/-- Any connected finite support with the two-low-degree property can be
peeled at a nonroot vertex of degree at most two. -/
theorem exists_rooted_peel (hLow : HasTwoLowDegrees G) {S : Finset V} {r : V}
    (hS : RootConnected G S r) (hcard : 2 ≤ S.card) :
    ∃ v ∈ S, v ≠ r ∧ supportDegree G S v ≤ 2 ∧ RootConnected G (S.erase v) r := by
  classical
  induction hsize : S.card using Nat.strong_induction_on generalizing S r with
  | h n ih =>
    obtain ⟨a, ha, b, hb, hab, haL, hbL⟩ := hLow S hcard
    obtain ⟨x, hx, hxr, hxL⟩ : ∃ x ∈ S, x ≠ r ∧ supportDegree G S x ≤ 2 := by
      by_cases h : a = r
      · exact ⟨b, hb, h ▸ hab.symm, hbL⟩
      · exact ⟨a, ha, h, haL⟩
    let T := S.erase x
    have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hxr.symm, hS.1⟩
    by_cases hconn : RootConnected G T r
    · exact ⟨x, hx, hxr, hxL, hconn⟩
    have hfail : ¬∀ w ∈ T, (restrictedGraph G T).Reachable r w := fun h ↦ hconn ⟨hrT, h⟩
    push Not at hfail
    obtain ⟨a, haT, haNo⟩ := hfail
    let C := T.filter fun w ↦ (restrictedGraph G T).Reachable a w
    let U := insert x C
    have haC : a ∈ C := Finset.mem_filter.mpr ⟨haT, Reachable.rfl⟩
    have hxC : x ∉ C := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1 rfl
    have hrC : r ∉ C := fun h ↦ haNo (Finset.mem_filter.mp h).2.symm
    have hCS : C ⊆ S := fun _ hv ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1
    have hUS : U ⊆ S := Finset.insert_subset hx hCS
    have hRU : r ∉ U := by
      simp [U, hxr.symm, hrC]
    have hsmall : U.card < n := by
      rw [← hsize]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUS, fun h ↦ hRU (h ▸ hS.1)⟩)
    have hUC : 2 ≤ U.card := by
      rw [Finset.card_insert_of_notMem hxC]
      have h := Finset.card_pos.mpr ⟨a, haC⟩
      omega
    have hClosed {u v} (hu : u ∈ C) (hv : v ∈ S) (ha : G.Adj u v) (hne : v ≠ x) : v ∈ C := by
      obtain ⟨huT, huR⟩ := Finset.mem_filter.mp hu
      have hvT : v ∈ T := Finset.mem_erase.mpr ⟨hne, hv⟩
      have e : (restrictedGraph G T).Adj u v := ⟨ha, huT, hvT⟩
      exact Finset.mem_filter.mpr ⟨hvT, huR.trans e.reachable⟩
    obtain ⟨a', ha'C, ha'Adj⟩ := root_adjacent_to_component G hxC
      ((hS.changeRoot hx).2 a (hCS haC)) haC hClosed
    have hU : RootConnected G U x := by
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact Reachable.rfl
      · have e : (restrictedGraph G U).Adj x a' :=
          ⟨ha'Adj, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha'C⟩
        exact e.reachable.trans (peel_component_reachable G (Finset.mem_filter.mp hyC).2
          (Finset.mem_filter.mp ha'C).2 fun z hz h ↦
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, h⟩))
    obtain ⟨v, hv, hvx, hvL, hvU⟩ := ih _ hsmall hU hUC rfl
    have hvC : v ∈ C := (Finset.mem_insert.mp hv).resolve_left hvx
    have hvr : v ≠ r := fun h ↦ hrC (h ▸ hvC)
    have hvDeg : supportDegree G S v = supportDegree G U v := by
      unfold supportDegree
      congr 1
      ext w
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨?_, hadj⟩
        by_cases hwx : w = x
        · exact Finset.mem_insert.mpr (Or.inl hwx)
        · exact Finset.mem_insert_of_mem (hClosed hvC hwS hadj hwx)
      · obtain ⟨hwU, hadj⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hUS hwU, hadj⟩
    have hrS' : r ∈ S.erase v := Finset.mem_erase.mpr ⟨hvr.symm, hS.1⟩
    have hxS' : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hvx.symm, hx⟩
    have hS' : RootConnected G (S.erase v) x := by
      refine ⟨hxS', ?_⟩
      intro w hw
      have hwS := Finset.mem_of_mem_erase hw
      by_cases hwC : w ∈ C
      · have hwU : w ∈ U.erase v :=
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw, Finset.mem_insert_of_mem hwC⟩
        exact (hvU.2 w hwU).mono (restrictedGraph_mono G
          (fun _ hz ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hz, hUS (Finset.mem_of_mem_erase hz)⟩))
      · exact (reach_outside_component G ((hS.changeRoot hx).2 w hwS) hwC hClosed).mono
          (restrictedGraph_mono G (fun q hq ↦ Finset.mem_erase.mpr
            ⟨fun he ↦ (Finset.mem_sdiff.mp hq).2 (he ▸ hvC), (Finset.mem_sdiff.mp hq).1⟩))
    exact ⟨v, hUS hv, hvr, hvDeg.trans_le hvL, hS'.changeRoot hrS'⟩


section SquareLattice

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)

variable {width height : ℕ}

private def diagonal (x : SquareLatticeVertex width height) : ℕ := x.1.val + x.2.val

private theorem squareLattice_degree_le_two_of_extreme
    (S : Finset (SquareLatticeVertex width height)) (x : SquareLatticeVertex width height)
    (hside : (∀ y ∈ S, diagonal x ≤ diagonal y) ∨ ∀ y ∈ S, diagonal y ≤ diagonal x) :
    supportDegree (squareLatticeGraph width height) S x ≤ 2 := by
  classical
  let H := S.filter (squareLatticeHorizontalNeighbor x)
  let W := S.filter (squareLatticeVerticalNeighbor x)
  have heq : S.filter ((squareLatticeGraph width height).Adj x) = H ∪ W := by
    ext y
    simp [H, W, and_or_left]
  have hH : H.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    obtain ⟨huS, huH⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hvH⟩ := Finset.mem_filter.mp hv
    have hu₂ := congrArg Fin.val huH.1
    have hv₂ := congrArg Fin.val hvH.1
    have hw₁ : u.1.val = v.1.val := by
      rcases hside with h | h
      · have h₁ := h u huS
        have h₂ := h v hvS
        unfold diagonal at h₁ h₂
        rcases huH.2 with hU | hU <;> rcases hvH.2 with hV | hV <;> omega
      · have h₁ := h u huS
        have h₂ := h v hvS
        unfold diagonal at h₁ h₂
        rcases huH.2 with hU | hU <;> rcases hvH.2 with hV | hV <;> omega
    exact Prod.ext (Fin.ext hw₁) (huH.1.symm.trans hvH.1)
  have hW : W.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    obtain ⟨huS, huW⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hvW⟩ := Finset.mem_filter.mp hv
    have hu₁ := congrArg Fin.val huW.1
    have hv₁ := congrArg Fin.val hvW.1
    have hw₂ : u.2.val = v.2.val := by
      rcases hside with h | h
      · have h₁ := h u huS
        have h₂ := h v hvS
        unfold diagonal at h₁ h₂
        rcases huW.2 with hU | hU <;> rcases hvW.2 with hV | hV <;> omega
      · have h₁ := h u huS
        have h₂ := h v hvS
        unfold diagonal at h₁ h₂
        rcases huW.2 with hU | hU <;> rcases hvW.2 with hV | hV <;> omega
    exact Prod.ext (huW.1.symm.trans hvW.1) (Fin.ext hw₂)
  rw [supportDegree, heq]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem squareLattice_hasTwoLowDegrees (width height : ℕ) : HasTwoLowDegrees (squareLatticeGraph width height) := by
  intro S hS
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S diagonal hne
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S diagonal hne
  by_cases huv : u = v
  · subst v
    have hSame (x) (hx : x ∈ S) : diagonal x = diagonal u := le_antisymm (hmax x hx) (hmin x hx)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hExtreme (x) (hx : x ∈ S) : supportDegree (squareLatticeGraph width height) S x ≤ 2 :=
      squareLattice_degree_le_two_of_extreme S x (Or.inl fun y hy ↦ (hSame x hx).le.trans (hmin y hy))
    exact ⟨a, ha, b, hb, hab, hExtreme a ha, hExtreme b hb⟩
  · exact ⟨u, hu, v, hv, huv, squareLattice_degree_le_two_of_extreme S u (Or.inl hmin),
      squareLattice_degree_le_two_of_extreme S v (Or.inr hmax)⟩

end SquareLattice


/-- A connected growth order, built by adjoining one site at a time. The
index counts exactly those additions with a single predecessor. -/
inductive RootedPeeling (r : V) : Finset V → ℕ → Prop where
  | root : RootedPeeling r {r} 0
  | append {S : Finset V} {k : ℕ} {v : V} (h : RootedPeeling r S k) (hv : v ∉ S)
      (hpos : 0 < supportDegree G S v) (hle : supportDegree G S v ≤ 2) :
      RootedPeeling r (insert v S) (k + if supportDegree G S v = 1 then 1 else 0)

private theorem supportDegree_pos_of_rootConnected {S : Finset V} {r v : V}
    (hS : RootConnected G S r) (hv : v ∈ S) (hne : v ≠ r) : 0 < supportDegree G (S.erase v) v := by
  obtain ⟨walk⟩ := (hS.2 v hv).symm
  cases walk with
  | nil => exact (hne rfl).elim
  | cons ha _ =>
    refine Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha.1.ne', ha.2.2⟩, ha.1⟩⟩

/-- The one- and two-predecessor order used in the planar contour bounds. -/
theorem rootConnected_peeling (hLow : HasTwoLowDegrees G) {S : Finset V} {r : V}
    (hS : RootConnected G S r) : ∃ k, RootedPeeling G r S k := by
  induction hsize : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hc : 2 ≤ S.card
    · obtain ⟨v, hv, hne, hdeg, hconn⟩ := exists_rooted_peel G hLow hS hc
      have hlt : (S.erase v).card < n := by
        rw [← hsize]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨k, hk⟩ := ih _ hlt hconn rfl
      have hUpper : supportDegree G (S.erase v) v ≤ 2 :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hdeg
      have h := hk.append (Finset.notMem_erase v S) (supportDegree_pos_of_rootConnected G hS hv hne) hUpper
      rw [Finset.insert_erase hv] at h
      exact ⟨_, h⟩
    · have hEq : S = {r} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hS.1) ?_
        simpa using (show S.card ≤ 1 by omega)
      subst S
      exact ⟨0, .root⟩

private theorem sum_supportDegree_insert (S : Finset V) (v : V) (hv : v ∉ S) :
    (∑ w ∈ insert v S, supportDegree G (insert v S) w) =
      (∑ w ∈ S, supportDegree G S w) + 2 * supportDegree G S v := by
  have hSelf : supportDegree G (insert v S) v = supportDegree G S v := by
    simp [supportDegree, Finset.filter_insert]
  have hOther (w : V) : supportDegree G (insert v S) w = supportDegree G S w + if G.Adj v w then 1 else 0 := by
    by_cases hAdj : G.Adj v w
    · have hv' : v ∉ S.filter (G.Adj w) := fun h ↦ hv (Finset.mem_filter.mp h).1
      simp [supportDegree, Finset.filter_insert, hAdj, hAdj.symm, Finset.card_insert_of_notMem hv']
    · have hAdj' : ¬ G.Adj w v := fun h ↦ hAdj h.symm
      simp [supportDegree, Finset.filter_insert, hAdj, hAdj']
  have hSum : (∑ w ∈ S, if G.Adj v w then (1 : ℕ) else 0) = supportDegree G S v := by
    simpa only [supportDegree, Nat.cast_id] using Finset.sum_boole (R := ℕ) (G.Adj v) S
  rw [Finset.sum_insert hv, hSelf]
  simp_rw [hOther]
  rw [Finset.sum_add_distrib, hSum]
  omega

/-- Double counting the edges in a peeling gives the exact number of
one-predecessor vertices. The perimeter of the embedded support is
four times its area minus the sum of the internal degrees. -/
theorem RootedPeeling.degree_sum {r : V} {S : Finset V} {k : ℕ}
    (h : RootedPeeling G r S k) :
    (∑ w ∈ S, supportDegree G S w) + 2 * k + 4 = 4 * S.card := by
  induction h with
  | root => simp [supportDegree]
  | @append S k v _ hv hpos hle ih =>
    rw [sum_supportDegree_insert G S v hv, Finset.card_insert_of_notMem hv]
    split <;> omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The graph-theoretic premise can equivalently be supplied by a connected
induced graph in mathlib's representation. -/
theorem rootConnected_of_induce_connected {S : Finset V} {r : V}
    (hS : (G.induce (S : Set V)).Connected) (hr : r ∈ S) : RootConnected G S r := by
  refine ⟨hr, fun v hv ↦ ?_⟩
  let f : G.induce (S : Set V) →g restrictedGraph G S :=
    ⟨Subtype.val, fun {u w} h ↦ ⟨h, u.property, w.property⟩⟩
  exact (hS.preconnected ⟨r, hr⟩ ⟨v, hv⟩).map f

open ManyBody (SquareLatticeVertex squareLatticeGraph)

/-- The exact planar one-predecessor count for rooted connected supports,
using the square lattice already provided by QICLean. -/
theorem squareLattice_rooted_peeling {width height : ℕ}
    {S : Finset (SquareLatticeVertex width height)} {r : SquareLatticeVertex width height}
    (hS : ((squareLatticeGraph width height).induce (S : Set (SquareLatticeVertex width height))).Connected)
    (hr : r ∈ S) :
    ∃ k, RootedPeeling (squareLatticeGraph width height) r S k ∧
      (∑ w ∈ S, supportDegree (squareLatticeGraph width height) S w) + 2 * k + 4 = 4 * S.card := by
  obtain ⟨k, hk⟩ := rootConnected_peeling _ (squareLattice_hasTwoLowDegrees width height)
    (rootConnected_of_induce_connected _ hS hr)
  exact ⟨k, hk, hk.degree_sum _⟩

end PEPSProofs.ReadoutBorn

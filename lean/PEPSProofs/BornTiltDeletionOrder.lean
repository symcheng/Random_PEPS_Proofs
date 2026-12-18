import PEPSProofs.ReadoutDeletionNeighborhoodOrder
import PEPSProofs.GraphPredecessor
import Mathlib.Data.List.NodupEquivFin

/-! A breadth-first deletion order for the shared removal of target,
prefix, and traced active sets in `ext:prop:tilted`. -/

namespace PEPSProofs.ReadoutBorn

open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [DecidableEq V]

/-- A distance-ordered enumeration of a finite support. The predecessor is
an edge of the original graph, and both endpoints belong to the support. -/
structure BornDeletionOrder (G : SimpleGraph V) (W : Finset V) (root : W) where
  enumerate : Fin W.card ≃ W
  root_first : (enumerate.symm root).val = 0
  distance_mono : Monotone (fun i ↦ (G.induce (W : Set V)).dist root (enumerate i))
  earlier_neighbor : ∀ i : Fin W.card, i.val ≠ 0 →
    ∃ j : Fin W.card, j < i ∧ G.Adj (enumerate j).val (enumerate i).val

/-- Any finite connected induced subgraph admits the order required by the
Born tilt, even if the ambient graph or the support is not a torus. -/
noncomputable def bornDeletionOrder (G : SimpleGraph V) (W : Finset V) (root : W)
    (hConn : (G.induce (W : Set V)).Connected) : BornDeletionOrder G W root := by
  classical
  let J := G.induce (W : Set V)
  let rel (a b : W) : Prop := J.dist root a ≤ J.dist root b
  letI : IsTrans W rel := ⟨fun _ _ _ ha hb ↦ Nat.le_trans ha hb⟩
  letI : Std.Total rel := ⟨fun a b ↦ Nat.le_total (J.dist root a) (J.dist root b)⟩
  letI : DecidableRel rel := fun a b ↦ Nat.decLe (J.dist root a) (J.dist root b)
  let all := (Finset.univ : Finset W).toList
  let sorted := all.mergeSort (rel · ·)
  have hPerm : sorted.Perm all := List.mergeSort_perm _ _
  have hSorted : sorted.Pairwise rel := List.pairwise_mergeSort' rel all
  have hDistinct : sorted.Nodup := hPerm.nodup_iff.mpr (Finset.nodup_toList _)
  have hEvery (v : W) : v ∈ sorted := hPerm.mem_iff.mpr (by simp [all])
  have hLength : sorted.length = W.card := hPerm.length_eq.trans (by simp [all])
  let e : Fin W.card ≃ W := (finCongr hLength.symm).trans
    (List.Nodup.getEquivOfForallMemList sorted hDistinct hEvery)
  have hMono : Monotone (fun i ↦ J.dist root (e i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hSorted.rel_get_of_lt (show finCongr hLength.symm i < finCongr hLength.symm j from hlt)
  let first : Fin W.card := ⟨0, Finset.card_pos.mpr ⟨root.val, root.property⟩⟩
  have hFirst : e first = root := by
    have hLe := hMono (show first ≤ e.symm root from Nat.zero_le _)
    change J.dist root (e first) ≤ J.dist root (e (e.symm root)) at hLe
    rw [e.apply_symm_apply, SimpleGraph.dist_self] at hLe
    exact ((hConn root (e first)).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLe)).symm
  have hr : (e.symm root).val = 0 := by
    rw [← hFirst, e.symm_apply_apply]
  refine ⟨e, hr, hMono, ?_⟩
  intro i hi
  have hne : e i ≠ root := by
    intro h
    have h' := congrArg (fun v ↦ (e.symm v).val) h
    rw [e.symm_apply_apply, hr] at h'
    exact hi h'
  obtain ⟨y, hy, hDist⟩ := exists_adjacent_closer hConn root (e i) hne
  refine ⟨e.symm y, ?_, ?_⟩
  · by_contra! h
    have hh := hMono h
    change J.dist root (e i) ≤ J.dist root (e (e.symm y)) at hh
    rw [e.apply_symm_apply] at hh
    exact (not_lt_of_ge hh) hDist
  · rw [e.apply_symm_apply]
    exact hy

namespace BornDeletionOrder

variable {G : SimpleGraph V} {W : Finset V} {root : W} (O : BornDeletionOrder G W root)

omit [DecidableEq V] in
@[simp] theorem enumerate_eq_root_iff (i : Fin W.card) :
    O.enumerate i = root ↔ i.val = 0 := by
  constructor
  · intro h
    have hi := congrArg (fun v ↦ (O.enumerate.symm v).val) h
    simpa only [Equiv.symm_apply_apply, O.root_first] using hi
  · intro hi
    have h : i = O.enumerate.symm root := Fin.ext (hi.trans O.root_first.symm)
    rw [h, Equiv.apply_symm_apply]

/-- The prefix of sites already removed before step `i`. -/
def deleted (i : ℕ) : Finset V :=
  (Finset.univ.filter fun j : Fin W.card ↦ j.val < i).image (fun j ↦ (O.enumerate j).val)

/-- Restrict an arbitrary active mask by removing the same prefix. -/
def remaining (A : Finset V) (i : ℕ) : Finset V := A \ O.deleted i

@[simp] theorem mem_deleted_enumerate (j : Fin W.card) (i : ℕ) :
    (O.enumerate j).val ∈ O.deleted i ↔ j.val < i := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    have hk' : k = j := O.enumerate.injective (Subtype.ext he)
    exact hk' ▸ (Finset.mem_filter.mp hk).2
  · intro h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

@[simp] theorem mem_remaining_enumerate (A : Finset V) (i : ℕ) (j : Fin W.card) :
    (O.enumerate j).val ∈ O.remaining A i ↔ (O.enumerate j).val ∈ A ∧ i ≤ j.val := by
  simp [remaining]

@[simp] theorem remaining_zero (A : Finset V) : O.remaining A 0 = A := by
  simp [remaining, deleted]

@[simp] theorem remaining_end (A : Finset V) : O.remaining A W.card = A \ W := by
  have hAll : O.deleted W.card = W := by
    ext v
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact (O.enumerate j).property
    · intro hv
      have h := (O.mem_deleted_enumerate (O.enumerate.symm ⟨v, hv⟩) W.card).mpr
        (O.enumerate.symm ⟨v, hv⟩).isLt
      simpa only [Equiv.apply_symm_apply] using h
  simp [remaining, hAll]

/-- Advancing one step erases the current vertex, which is a no-op in a
mask that never contained it. -/
theorem remaining_succ (A : Finset V) (i : Fin W.card) :
    O.remaining A (i.val + 1) = (O.remaining A i.val).erase (O.enumerate i).val := by
  have hPrefix : (Finset.univ.filter fun j : Fin W.card ↦ j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin W.card ↦ j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold remaining deleted
  rw [hPrefix, Finset.image_insert]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  tauto

theorem earlier_not_mem_remaining (A : Finset V) {i j : Fin W.card} (hji : j < i) :
    (O.enumerate j).val ∉ O.remaining A i.val := by
  intro h
  exact (not_lt_of_ge ((O.mem_remaining_enumerate A i.val j).mp h).2) hji

/-- The adjacent predecessor of the current nonroot vertex is inactive in
every remaining mask simultaneously. -/
theorem exists_earlier_adj_inactive (i : Fin W.card) (hi : i.val ≠ 0) :
    ∃ j : Fin W.card, j < i ∧ G.Adj (O.enumerate j).val (O.enumerate i).val ∧
      ∀ A : Finset V, (O.enumerate j).val ∉ O.remaining A i.val := by
  obtain ⟨j, hji, hadj⟩ := O.earlier_neighbor i hi
  exact ⟨j, hji, hadj, fun A ↦ O.earlier_not_mem_remaining A hji⟩

end BornDeletionOrder

section ClosedNeighborhood

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
/-- An explicit common closed leg using the original graph's edge labels.
Every mask obtained by deleting the prefix gives the same inactive endpoint. -/
theorem BornDeletionOrder.exists_common_closed_leg {W : Finset V} {root : W}
    (O : BornDeletionOrder G W root) (i : Fin W.card) (hi : i.val ≠ 0) :
    ∃ (j : Fin W.card) (e : IncidentEdge G (O.enumerate i).val) (f : IncidentEdge G (O.enumerate j).val),
      j < i ∧ (O.enumerate i).val ≠ (O.enumerate j).val ∧ e.val = f.val ∧
        ∀ A : Finset V, (O.enumerate j).val ∉ O.remaining A i.val := by
  obtain ⟨j, hj, hadj, hInactive⟩ := O.exists_earlier_adj_inactive i hi
  let edge := ManyBody.Edge.ofAdj hadj
  have hiEnd : edge.val.1 = (O.enumerate i).val ∨ edge.val.2 = (O.enumerate i).val :=
    (ManyBody.Edge.ofAdj_endpoints hadj).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)
  have hjEnd : edge.val.1 = (O.enumerate j).val ∨ edge.val.2 = (O.enumerate j).val :=
    (ManyBody.Edge.ofAdj_endpoints hadj).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  exact ⟨j, ⟨edge, hiEnd⟩, ⟨edge, hjEnd⟩, hj, hadj.ne.symm, rfl, hInactive⟩

/-- The order for `W = N[S]` can start at any specified point of the support,
in particular at either hole of the response. -/
noncomputable def bornClosedNeighborhoodDeletionOrder (S : Finset V) (root : S)
    (hS : (G.induce (S : Set V)).Connected) :
    BornDeletionOrder G (closedSupportNeighborhood G S) ⟨root.val, Finset.mem_union_left _ root.property⟩ :=
  bornDeletionOrder G _ _ (closedSupportNeighborhood_connected S hS)

end ClosedNeighborhood

end PEPSProofs.ReadoutBorn

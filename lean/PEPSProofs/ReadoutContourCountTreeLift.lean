import TNLean.PEPS.RegularWalkHolonomy
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! Lift step labels on a spanning tree while preserving all steps of
a subgraph already represented by vertex coordinates. -/

open ManyBody (Edge)
open TNLean.PEPS (regularDirectedTransport regularDirectedTransport_symm regularWalkHolonomy
  regularWalkHolonomy_cons regularWalkHolonomy_append)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {V M : Type*} [LinearOrder V] [Group M]

private theorem exists_tree_potential {T : SimpleGraph V} (hT : T.IsTree) (root : V)
    (u : Edge T → M) :
    ∃ k : V → M, k root = 1 ∧
      ∀ {a b : V} (e : T.Adj a b), k b * (k a)⁻¹ = regularDirectedTransport u e := by
  classical
  choose p hp hu using (fun v ↦ hT.existsUnique_path v root)
  let k (v : V) : M := (regularWalkHolonomy u (p v))⁻¹
  refine ⟨k, ?_, ?_⟩
  · have h0 : p root = Walk.nil := (hu root _ Walk.IsPath.nil).symm
    simp [k, h0]
  · intro a b e
    by_cases h : a ∈ (p b).support
    · have hp₁ : (p b).takeUntil a h = e.symm.toWalk :=
        (hT.existsUnique_path b a).unique ((hp b).takeUntil h) e.symm.isPath_toWalk
      have hp₂ : (p b).dropUntil a h = p a :=
        (hT.existsUnique_path a root).unique ((hp b).dropUntil h) (hp a)
      have hSplit : p b = (e.symm.toWalk).append (p a) := by
        exact (Walk.take_spec (p b) h).symm.trans (congrArg₂ Walk.append hp₁ hp₂)
      dsimp only [k]
      rw [hSplit, regularWalkHolonomy_append]
      change (regularWalkHolonomy u (p a) * (1 * regularDirectedTransport u e.symm))⁻¹ *
        (regularWalkHolonomy u (p a))⁻¹⁻¹ = _
      rw [one_mul, regularDirectedTransport_symm u e]
      group
    · have hPath : p a = Walk.cons e (p b) :=
        (hu a _ ((Walk.cons_isPath_iff e (p b)).mpr ⟨hp b, h⟩)).symm
      dsimp only [k]
      rw [hPath, regularWalkHolonomy_cons]
      group

private def edgeInclude {T Γ : SimpleGraph V} (hT : T ≤ Γ) (e : Edge T) : Edge Γ :=
  ⟨e.val, e.property.1, hT e.property.2⟩

private theorem directedTransport_edgeInclude {T Γ : SimpleGraph V} (hT : T ≤ Γ)
    (u : Edge Γ → M) {a b : V} (e : T.Adj a b) :
    regularDirectedTransport (u ∘ edgeInclude hT) e = regularDirectedTransport u (hT e) := by
  have hEdge : edgeInclude hT (Edge.ofAdj e) = Edge.ofAdj (hT e) := by
    rcases lt_or_gt_of_ne e.ne with h | h
    · rw [Edge.ofAdj_of_lt e h, Edge.ofAdj_of_lt (hT e) h]
      rfl
    · rw [Edge.ofAdj_of_gt e h, Edge.ofAdj_of_gt (hT e) h]
      rfl
  simp only [regularDirectedTransport, Function.comp_apply, hEdge]

omit [LinearOrder V] [Group M] in
private theorem connected_eq_of_adj_eq {Γ : SimpleGraph V} {a b : V}
    (h : Γ.Reachable a b) (f : V → M) (he : ∀ {x y}, Γ.Adj x y → f x = f y) : f a = f b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih => exact (he e).trans ih

/-- Given coordinates on all retained edges, a spanning tree of the original
connected graph determines a new coordinate function that preserves every
retained edge and all edges in that tree. This is the step used to rejoin
the pieces after opening a torus across two seams. -/
theorem exists_tree_potential_rejoining {Γ H : SimpleGraph V} (hConn : Γ.Connected) (hH : H ≤ Γ)
    (root : V) (u : Edge Γ → M) (base : V → M)
    (hFlat : ∀ {a b : V} (e : H.Adj a b), base b * (base a)⁻¹ = regularDirectedTransport u (hH e)) :
    ∃ (T : SimpleGraph V) (hT : T ≤ Γ) (k : V → M), T.IsTree ∧ k root = base root ∧
      (∀ {a b : V} (e : T.Adj a b), k b * (k a)⁻¹ = regularDirectedTransport u (hT e)) ∧
      (∀ {a b : V} (e : H.Adj a b), k b * (k a)⁻¹ = regularDirectedTransport u (hH e)) := by
  obtain ⟨F, hF, hAcyclic, hReach⟩ := H.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hT, hTree⟩ := hConn.exists_isTree_le_of_le_of_isAcyclic (hF.trans hH) hAcyclic
  obtain ⟨p, hRoot, hp⟩ := exists_tree_potential hTree root (u ∘ edgeInclude hT)
  have hP {a b : V} (e : T.Adj a b) :
      p b * (p a)⁻¹ = regularDirectedTransport u (hT e) :=
    (hp e).trans (directedTransport_edgeInclude hT u e)
  let k (x : V) := p x * base root
  have hk {a b : V} (e : T.Adj a b) :
      k b * (k a)⁻¹ = regularDirectedTransport u (hT e) := by
    calc
      _ = p b * (p a)⁻¹ := by dsimp only [k]; group
      _ = _ := hP e
  refine ⟨T, hT, k, hTree, by simp [k, hRoot], hk, ?_⟩
  intro a b headge
  have eF : F.Reachable a b := hReach ▸ headge.reachable
  have heq : (base a)⁻¹ * k a = (base b)⁻¹ * k b := by
    apply connected_eq_of_adj_eq eF
    intro x y exy
    have hs : k y * (k x)⁻¹ = base y * (base x)⁻¹ := (hk (hFT exy)).trans (hFlat (hF exy)).symm
    calc
      _ = (base y)⁻¹ * (base y * (base x)⁻¹) * k x := by group
      _ = _ := by rw [← hs]; group
  rw [← hFlat headge]
  calc
    _ = base b * ((base b)⁻¹ * k b) * (k a)⁻¹ := by group
    _ = _ := by rw [← heq]; group

end PEPSProofs.ReadoutBorn

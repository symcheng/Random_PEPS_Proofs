import PEPSProofs.ReadoutDeletionPeelingTransport
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! The actual torus support inherits its rooted deletion order from a
sparse opening, with at most the manuscript's seam loss. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem supportDegree_sum_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ v ∈ S, supportDegree G S v) = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have hdegree (v : S) : supportDegree G S v.val = (G.induce (S : Set V)).degree v := by
    change (S.filter (G.Adj v.val)).card = ((G.induce (S : Set V)).neighborFinset v).card
    apply Finset.card_bij (fun u hu ↦ (⟨u, (Finset.mem_filter.mp hu).1⟩ : S))
    · intro u hu
      exact ((G.induce _).mem_neighborFinset _ _).mpr ((Finset.mem_filter.mp hu).2)
    · intro u _ w _ h
      exact congrArg Subtype.val h
    · intro u hu
      exact ⟨u.val, Finset.mem_filter.mpr ⟨u.property, ((G.induce _).mem_neighborFinset _ _).mp hu⟩, rfl⟩
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.sum_attach]
  rw [Finset.univ_eq_attach S]
  exact Finset.sum_congr rfl fun v _ ↦ hdegree v

private def liftedDeletionGraph {V X : Type*} (W : Finset V) (A : Finset X)
    (Q : SimpleGraph X) (e : W ≃ A) : SimpleGraph V where
  Adj x y := ∃ hx : x ∈ W, ∃ hy : y ∈ W, Q.Adj (e ⟨x, hx⟩).val (e ⟨y, hy⟩).val
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ Q.irrefl h⟩

private noncomputable instance liftedDeletionGraphDecRel {V X : Type*} (W : Finset V) (A : Finset X)
    (Q : SimpleGraph X) (e : W ≃ A) : DecidableRel (liftedDeletionGraph W A Q e).Adj :=
  Classical.decRel _

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- A sparse opening produces an explicit predecessor order in a subgraph
of the actual torus. The displayed integer bound is equivalent to the
one-predecessor count with perimeter and seam errors. -/
theorem torus_rootedDeletionPeeling (W : Finset (TorusVertex L L)) (r : W)
    (hW : ((torusGraph L L).induce (W : Set (TorusVertex L L))).Connected) :
    ∃ (J : SimpleGraph (TorusVertex L L)) (dec : DecidableRel J.Adj) (k : ℕ),
      J ≤ torusGraph L L ∧ @RootedPeeling _ _ J dec r.val W k ∧
      (2 * k + 4) * L ≤ supportBoundaryCount (torusGraph L L) W * L + 4 * W.card := by
  classical
  let n := W.card
  let S : RootedTorusSupport r.val n := ⟨W, r.property, rfl, hW⟩
  obtain ⟨encode, _, hLift⟩ := exists_injective_torus_box_lift r.val n
  let A := encode S
  let Q := squareLatticeGraph (2 * n + 1) (2 * n + 1)
  obtain ⟨f, e, hf, hLoss, hEdges⟩ := hLift S
  let J := liftedDeletionGraph W A.val Q e
  have hJ : J ≤ torusGraph L L := by
    intro x y h
    obtain ⟨hx, hy, hxy⟩ := h
    have hz := integerSquareGraph_adj_projection (L := L) ((hEdges ⟨x, hx⟩ ⟨y, hy⟩).mp hxy)
    simpa only [hf] using hz
  let project (v : SquareLatticeVertex (2 * n + 1) (2 * n + 1)) : TorusVertex L L :=
    if hv : v ∈ A.val then (e.symm ⟨v, hv⟩).val else r.val
  have hp (a : W) : project (e a).val = a.val := by
    unfold project
    rw [dite_eq_left (e a).property, Equiv.symm_apply_apply]
  have hInj : Set.InjOn project (A.val : Set (SquareLatticeVertex (2 * n + 1) (2 * n + 1))) := by
    intro x hx y hy hxy
    have h1 : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      have hx' : x ∈ A.val := hx
      have hy' : y ∈ A.val := hy
      simpa only [project, dite_eq_left hx', dite_eq_left hy'] using hxy
    exact congrArg Subtype.val (e.symm.injective h1)
  have hRel (x) (hx : x ∈ A.val) (y) (hy : y ∈ A.val) :
      J.Adj (project x) (project y) ↔ Q.Adj x y := by
    have hxW : project x ∈ W := by simpa only [project, dite_eq_left hx] using (e.symm ⟨x, hx⟩).property
    have hyW : project y ∈ W := by simpa only [project, dite_eq_left hy] using (e.symm ⟨y, hy⟩).property
    have hxE : e ⟨project x, hxW⟩ = ⟨x, hx⟩ := by
      have he : (⟨project x, hxW⟩ : W) = e.symm ⟨x, hx⟩ := by
        apply Subtype.ext
        simp only [project, dite_eq_left hx]
      rw [he, Equiv.apply_symm_apply]
    have hyE : e ⟨project y, hyW⟩ = ⟨y, hy⟩ := by
      have he : (⟨project y, hyW⟩ : W) = e.symm ⟨y, hy⟩ := by
        apply Subtype.ext
        simp only [project, dite_eq_left hy]
      rw [he, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨_, _, hxy⟩
      change Q.Adj (e ⟨project x, hxW⟩).val (e ⟨project y, hyW⟩).val at hxy
      rwa [hxE, hyE] at hxy
    · intro hxy
      exact ⟨hxW, hyW, by rwa [hxE, hyE]⟩
  have hImage : A.val.image project = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      simpa only [project, dite_eq_left hv] using (e.symm ⟨v, hv⟩).property
    · intro hx
      exact Finset.mem_image.mpr ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property, hp ⟨x, hx⟩⟩
  obtain ⟨k, hOrd, hSum⟩ := squareLattice_rooted_peeling (r := (e r).val) A.property.2.2 (e r).property
  have hTransport := rootedPeeling_image project A.val hInj hRel hOrd (fun _ h ↦ h)
  rw [hp, hImage] at hTransport
  refine ⟨J, inferInstance, k, hJ, hTransport, ?_⟩
  have hb := supportBoundaryCount_add_twice_internal (torusGraph L L) W
  rw [show (∑ v ∈ W, (torusGraph L L).degree v) = 4 * W.card by simp [torus_degree_four, Nat.mul_comm]] at hb
  have hInt := torus_internalEdges_le_box_add_lost W A.val f e hf hEdges
  rw [supportDegree_sum_edges] at hSum
  have hSize : A.val.card = W.card := A.property.1
  rw [hSize] at hSum
  have hK : 2 * k + 4 ≤ supportBoundaryCount (torusGraph L L) W + 2 * (lostIntegerLiftEdges W f).card := by omega
  change (lostIntegerLiftEdges W f).card * L ≤ 2 * W.card at hLoss
  calc
    _ ≤ (supportBoundaryCount (torusGraph L L) W + 2 * (lostIntegerLiftEdges W f).card) * L :=
      Nat.mul_le_mul_right L hK
    _ = supportBoundaryCount (torusGraph L L) W * L + 2 * ((lostIntegerLiftEdges W f).card * L) := by ring
    _ ≤ _ := by omega

end PEPSProofs.ReadoutBorn

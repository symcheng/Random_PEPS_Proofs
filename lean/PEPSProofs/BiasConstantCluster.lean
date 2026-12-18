import PEPSProofs.BiasConstantActiveLabels
import PEPSProofs.BiasConstantInducedGram

/-! Connectivity of the marked component in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {A K : Finset V} {a : DoubleConfig V} {v : V}

def restrictPair (K : Finset V) (a : DoubleConfig V) : DoubleConfig ↥(K : Set V) :=
  (restrictCopy K a.1, restrictCopy K a.2)

omit [DecidableEq V] in
theorem restrict_mark (K : Finset V) (a : DoubleConfig V) (u w : (K : Set V)) :
    s(u,w) ∈ doubleMarks (restrictPair K a) ↔ s(u.val,w.val) ∈ doubleMarks a := by
  rw [← not_iff_not, unmarked_iff, unmarked_iff]
  rfl

omit [DecidableEq V] in
theorem markGraph_restrict (K : Finset V) (a : DoubleConfig V) :
    markGraph (restrictPair K a) = (markGraph a).induce (K : Set V) := by
  ext u w
  change (s(u,w) ∈ doubleMarks (restrictPair K a) ∧ u ≠ w) ↔
    (s(u.val,w.val) ∈ doubleMarks a ∧ u.val ≠ w.val)
  simp only [restrict_mark, ne_eq, Subtype.val_inj]

omit [DecidableEq V] in
theorem cluster_connected (v : V) (a : DoubleConfig V) :
    ((markGraph a).induce (cluster v a : Set V)).Connected := by
  let C := (markGraph a).connectedComponentMk v
  have he : (cluster v a : Set V) = C.supp := by
    ext u
    rw [Finset.mem_coe, mem_cluster, ConnectedComponent.mem_supp_iff]
    exact reachable_comm.trans ConnectedComponent.eq.symm
  rw [he]
  exact C.connected_toSimpleGraph

omit [DecidableEq V] in
theorem cluster_eq_of_cut (hv : v ∈ K)
    (hc : ((markGraph a).induce (K : Set V)).Connected)
    (hcut : ∀ u ∈ K, ∀ w ∉ K, s(u,w) ∉ doubleMarks a) :
    cluster v a = K := by
  ext u
  rw [mem_cluster]
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hv
    | tail _ he ih => exact by_contra fun hn ↦ hcut _ ih _ hn he.1
  · intro hu
    exact (hc.preconnected ⟨v,hv⟩ ⟨u,hu⟩).map
      (SimpleGraph.Embedding.induce (G := markGraph a) (K : Set V)).toHom

variable [DecidableRel G.Adj]

theorem mem_doubleConfigs :
    a ∈ doubleConfigs G ↔
    (∀ u w, s(u,w) ∈ doubleMarks a → G.Adj u w) ∧ (markGraph a).Connected := by
  simp only [doubleConfigs, Finset.mem_filter, Finset.mem_univ, true_and, mem_spanningSets,
    markGraph]
  refine and_congr_left' ?_
  constructor
  · exact fun h u w he ↦ mem_edgeFinset.mp (h he)
  · rintro h ⟨u,w⟩ he
    exact mem_edgeFinset.mpr (h u w he)

theorem restrictPair_mem (ha : Valid G A a) (hk : cluster v a = K) :
    restrictPair K a ∈ doubleConfigs (G.induce (K : Set V)) := by
  rw [mem_doubleConfigs, markGraph_restrict]
  constructor
  · exact fun u w he ↦ (ha.edge u.val w.val ((restrict_mark K a u w).mp he)).1
  · rw [← hk]
    exact cluster_connected v a

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem cluster_cut (hk : cluster v a = K) (u : V) (hu : u ∈ K) (w : V) (hw : w ∉ K) :
    s(u,w) ∉ doubleMarks a := by
  subst K
  exact fun he ↦ hw (cluster_closed hu he)

end PEPSProofs.BiasConstant

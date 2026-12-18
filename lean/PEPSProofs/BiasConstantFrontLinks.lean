import PEPSProofs.BiasConstantFrontSets
import PEPSProofs.ReadoutDeletionEightShapeLeafTariff

/-! Count edges, and repeated contacts with sites awaiting a decision. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant.Front

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def deg (A : Finset V) (v : V) := (G.neighborFinset v ∩ A).card

def links (A B : Finset V) := ∑ z ∈ A, deg G B z

def innerEdges (A : Finset V) := (G.induce (A : Set V)).edgeFinset.card

def seen (F U : Finset V) := U.filter fun z ↦ ∃ v ∈ F, G.Adj z v

def overlap (F U : Finset V) := links G F U - (seen G F U).card

theorem links_comm (A B : Finset V) : links G A B = links G B A := by
  unfold links deg
  have h (U : Finset V) (v : V) : (G.neighborFinset v ∩ U).card =
      ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext u
    simp [and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
    if_congr (G.adj_comm w v) rfl rfl

theorem links_union {A B : Finset V} (C : Finset V) (h : Disjoint A B) :
    links G (A ∪ B) C = links G A C + links G B C := by
  exact Finset.sum_union h

theorem links_insert {z : V} {A : Finset V} (B : Finset V) (hz : z ∉ A) :
    links G (insert z A) B = deg G B z + links G A B := by
  exact Finset.sum_insert hz

theorem twice_innerEdges (A : Finset V) : 2 * innerEdges G A = links G A A := by
  refine Nat.add_left_cancel ((supportBoundaryCount_add_twice_internal G A).trans ?_)
  rw [supportBoundaryCount, links, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [deg, Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree]

theorem innerEdges_union {A B : Finset V} (h : Disjoint A B) :
    innerEdges G (A ∪ B) = innerEdges G A + innerEdges G B + links G A B := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_innerEdges, links_union G _ h, links_comm G A (A ∪ B),
    links_comm G B (A ∪ B), links_union G _ h, links_union G _ h,
    links_comm G B A, Nat.mul_add, Nat.mul_add, twice_innerEdges, twice_innerEdges]
  omega

theorem links_zero {A B : Finset V} (h : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w) :
    links G A B = 0 := by
  refine Finset.sum_eq_zero fun v hv ↦ Finset.card_eq_zero.mpr ?_
  exact Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    h v hv w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)

theorem innerEdges_insert {y : V} {A : Finset V} (h : y ∉ A) :
    innerEdges G (insert y A) = innerEdges G A + deg G A y := by
  have hd : innerEdges G {y} = 0 := by
    have hg := twice_innerEdges G {y}
    rw [links_zero G (by simp)] at hg
    omega
  have hu : Disjoint ({y} : Finset V) A := by simp [h]
  simpa [hd, links, add_comm] using innerEdges_union G hu

omit [Fintype V] [DecidableEq V] in
theorem mem_seen {F U : Finset V} {z : V} :
    z ∈ seen G F U ↔ z ∈ U ∧ ∃ v ∈ F, G.Adj z v := by
  exact Finset.mem_filter

theorem seen_le (F U : Finset V) : (seen G F U).card ≤ links G F U := by
  rw [links_comm, links]
  have he : seen G F U ⊆ U := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset he)
  calc
    _ = ∑ _v ∈ seen G F U, (1 : ℕ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨_,w,hw,had⟩ := (mem_seen G).mp hv
      exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr had,hw⟩⟩

omit [Fintype V] in
theorem seen_split (F : Finset V) {W U : Finset V} (h : W ⊆ U) :
    (seen G F U).card = (seen G F W).card + (seen G F (U \ W)).card := by
  have he : seen G F U = seen G F W ∪ seen G F (U \ W) := by
    ext z
    simp only [mem_seen, Finset.mem_union, Finset.mem_sdiff]
    by_cases hz : z ∈ W
    · simp [hz, h hz]
    · simp [hz]
  rw [he, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun z hz hz' ↦
    (Finset.mem_sdiff.mp ((mem_seen G).mp hz').1).2 ((mem_seen G).mp hz).1

theorem seen_insert (F U : Finset V) (y : V) :
    let W := G.neighborFinset y ∩ U
    (seen G (insert y F) U).card = W.card + (seen G F (U \ W)).card := by
  intro W
  rw [seen_split G _ (show W ⊆ U from Finset.inter_subset_right)]
  congr 2
  · ext z
    rw [mem_seen, Finset.exists_mem_insert]
    exact ⟨And.left, fun h ↦ ⟨h, Or.inl (((G.mem_neighborFinset y z).mp
      (Finset.mem_inter.mp h).1).symm)⟩⟩
  · ext z
    rw [mem_seen, Finset.exists_mem_insert, mem_seen]
    refine and_congr_right fun hz ↦ ?_
    have hn : ¬G.Adj z y := fun h ↦ (Finset.mem_sdiff.mp hz).2
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr h.symm,(Finset.mem_sdiff.mp hz).1⟩)
    simp [hn]

def fresh (F W U : Finset V) := seen G W U \ seen G F U

omit [Fintype V] in
theorem seen_union (F W U : Finset V) :
    (seen G (F ∪ W) U).card = (seen G F U).card + (fresh G F W U).card := by
  have h : seen G (F ∪ W) U = seen G F U ∪ fresh G F W U := by
    ext z
    simp only [fresh, Finset.mem_union, Finset.mem_sdiff, mem_seen,
      or_and_right, exists_or]
    by_cases hu : z ∈ U <;> by_cases hf : ∃ x ∈ F, G.Adj z x <;> simp [hu,hf]
  rw [h, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1

theorem overlap_insert (F U : Finset V) {y : V} (hy : y ∉ F) :
    let W := G.neighborFinset y ∩ U
    overlap G (insert y F) U = links G W F + overlap G F (U \ W) := by
  intro W
  have hs : W ⊆ U := Finset.inter_subset_right
  have hu : links G U F = links G W F + links G (U \ W) F := by
    rw [← links_union G _ (Finset.disjoint_left.mpr fun z hz hz' ↦
      (Finset.mem_sdiff.mp hz').2 hz), Finset.union_sdiff_of_subset hs]
  have hl := seen_le G F (U \ W)
  have hm : deg G U y = W.card := rfl
  rw [overlap, links_insert G U hy, seen_insert, hm, links_comm G F, hu,
    links_comm G (U \ W), overlap]
  unfold W at *
  omega

theorem overlap_split (F : Finset V) {U W : Finset V} (hs : W ⊆ U) :
    overlap G F U = (links G W F - (seen G F W).card) + overlap G F (U \ W) := by
  have hu : links G U F = links G W F + links G (U \ W) F := by
    rw [← links_union G _ (Finset.disjoint_left.mpr fun z hz hz' ↦
      (Finset.mem_sdiff.mp hz').2 hz), Finset.union_sdiff_of_subset hs]
  have hl := seen_le G F (U \ W)
  have hw := seen_le G F W
  rw [overlap, links_comm G F U, hu, links_comm G W, links_comm G (U \ W),
    seen_split G F hs, overlap]
  omega

theorem overlap_union {F W : Finset V} (hd : Disjoint F W) (U : Finset V) :
    overlap G (F ∪ W) U =
      overlap G F U + (links G W U - (fresh G F W U).card) := by
  have h := seen_le G F U
  have h' := (Finset.card_le_card (show fresh G F W U ⊆ seen G W U from
    Finset.sdiff_subset)).trans (seen_le G W U)
  rw [overlap, links_union G _ hd, seen_union, overlap]
  omega

theorem sum_degrees {P R : Finset V} (hd : Disjoint P R) (y : V) :
    deg G P y + deg G (front G P R) y + deg G R y + deg G (unseen G P R) y =
      G.degree y := by
  have hf : Disjoint (P ∪ R) (front G P R) := by
    refine Finset.disjoint_left.mpr fun z hz h ↦ ?_
    obtain ⟨hp,hr,_⟩ := mem_front.mp h
    exact (Finset.mem_union.mp hz).elim hp hr
  have add {A B : Finset V} (h : Disjoint A B) :
      deg G (A ∪ B) y = deg G A y + deg G B y := by
    rw [deg, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (h.mono Finset.inter_subset_right Finset.inter_subset_right)]
    rfl
  have hh := add (A := P ∪ R ∪ front G P R) (B := (P ∪ R ∪ front G P R)ᶜ)
    (Finset.disjoint_left.mpr fun _ h hc ↦ (Finset.mem_compl.mp hc) h)
  rw [Finset.union_compl, add hf, add hd] at hh
  have he : deg G Finset.univ y = G.degree y := by simp [deg]
  unfold unseen
  omega

end PEPSProofs.BiasConstant.Front

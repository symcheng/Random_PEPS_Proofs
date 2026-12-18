import PEPSProofs.BiasConstantCounts

/-! The evolving sets for a direct weighted count of connected supports. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P R : Finset V} {y : V}

/-- P contains accepted sites, R rejected sites. The remaining neighbors
of P are available for the next decision. -/
def front (G : SimpleGraph V) [DecidableRel G.Adj] (P R : Finset V) :=
  neighborhoodRing G P \ R

def unseen (G : SimpleGraph V) [DecidableRel G.Adj] (P R : Finset V) :=
  (P ∪ R ∪ front G P R)ᶜ

theorem mem_front : y ∈ front G P R ↔ y ∉ P ∧ y ∉ R ∧ ∃ p ∈ P, G.Adj y p := by
  simp only [front, Finset.mem_sdiff, neighborhoodRing, Finset.mem_biUnion,
    mem_neighborFinset]
  exact ⟨fun ⟨⟨p,hp,h,hn⟩,hr⟩ ↦ ⟨hn,hr,p,hp,h.symm⟩,
    fun ⟨hn,hr,p,hp,h⟩ ↦ ⟨⟨p,hp,h.symm,hn⟩,hr⟩⟩

theorem mem_unseen : y ∈ unseen G P R ↔ y ∉ P ∧ y ∉ R ∧ ∀ p ∈ P, ¬G.Adj y p := by
  simp only [unseen, Finset.mem_compl, Finset.mem_union, mem_front, not_or, not_and,
    not_exists]
  tauto

theorem front_reject : front G P (insert y R) = (front G P R).erase y := by
  ext z
  simp only [mem_front, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem unseen_reject (hy : y ∈ front G P R) :
    unseen G P (insert y R) = unseen G P R := by
  have hn : y ∉ unseen G P R := by simp [unseen, hy]
  ext z
  by_cases hz : z = y
  · subst z; simp [mem_unseen, hn, -not_and] at *
  · simp [mem_unseen, hz]

def opened (G : SimpleGraph V) [DecidableRel G.Adj] (P R : Finset V) (y : V) :=
  G.neighborFinset y ∩ unseen G P R

theorem front_accept : front G (insert y P) R =
    (front G P R).erase y ∪ opened G P R y := by
  ext z
  rw [mem_front, Finset.exists_mem_insert]
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, mem_front, opened,
    Finset.mem_inter, mem_neighborFinset, mem_unseen, G.adj_comm y z]
  have h : G.Adj z y → z ≠ y := fun h ↦ h.ne
  have hn : (∀ p ∈ P, ¬G.Adj z p) ↔ ¬∃ p ∈ P, G.Adj z p := by simp
  rw [hn, not_or]
  constructor
  · rintro ⟨⟨hne,hp⟩,hr,ha⟩
    by_cases e : ∃ p ∈ P, G.Adj z p
    · exact Or.inl ⟨hne,hp,hr,e⟩
    · exact Or.inr ⟨ha.resolve_right e,hp,hr,e⟩
  · rintro (⟨hne,hp,hr,e⟩ | ⟨ha,hp,hr,_⟩)
    · exact ⟨⟨hne,hp⟩,hr,Or.inr e⟩
    · exact ⟨⟨h ha,hp⟩,hr,Or.inl ha⟩

theorem unseen_accept (hy : y ∈ front G P R) :
    unseen G (insert y P) R = unseen G P R \ opened G P R y := by
  ext z
  by_cases h : z = y
  · subst z; simp [unseen, hy]
  rw [mem_unseen, Finset.forall_mem_insert, Finset.mem_sdiff]
  simp only [Finset.mem_insert, h, false_or, opened, Finset.mem_inter, mem_unseen,
    mem_neighborFinset, G.adj_comm y z]
  tauto

theorem front_disjoint_unseen (G : SimpleGraph V) [DecidableRel G.Adj] (P R : Finset V) :
    Disjoint (front G P R) (unseen G P R) := by
  exact Finset.disjoint_left.mpr fun z h ↦ by simp [unseen, h]

end PEPSProofs.BiasConstant

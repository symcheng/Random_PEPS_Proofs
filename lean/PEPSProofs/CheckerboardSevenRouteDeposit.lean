import PEPSProofs.CheckerboardSevenRouteFamily

/-! A fresh crossing edge changes the pending labels only on that edge. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I : Type*}

theorem edge_fresh (hd : Disjoint R S) (a : Seam G R S)
    (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T)) (i : I) :
    (e i).val ≠ a.val := by
  intro h
  apply he i
  rw [h, bonds_rev, bonds_union]
  exact Finset.mem_union_left _ ((bonds_seam hd).mpr a.property)

def addArrival (hd : Disjoint R S) (a : Seam G R S)
    (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T)) : (Unit ⊕ I) ↪ Rim G S where
  toFun := Sum.elim (fun _ ↦ ⟨a.val,bonds_rim hd.symm ((bonds_seam hd.symm).mpr
    (cross_reverse hd a.property))⟩) e
  inj' := by
    rintro (⟨⟩ | i) (⟨⟩ | j) h
    · rfl
    · exact (edge_fresh hd a e he j (congrArg Subtype.val h.symm)).elim
    · exact (edge_fresh hd a e he i (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr (e.injective h)

theorem arrival_exterior (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (a : Seam G R S) (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T))
    (u : Unit ⊕ I) : (addArrival hd a e he u).val ∉ bonds G S T := by
  rcases u with _ | i
  · exact cross_prior hr hs hd a.property
  · intro h
    apply he i
    rw [bonds_rev, bonds_union, bonds_rev G T S]
    exact Finset.mem_union_right _ h

theorem old_labels (hd : Disjoint R S)
    (a : Seam G R S) (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T))
    (k : Records G 7 S T) (b : LabelsOf (Unit ⊕ I) 7) (f : Rim G S) (h : f.val ≠ a.val) :
    registered T (addArrival hd a e he) k b f = registered T e k (fun i ↦ b (.inr i)) f := by
  by_cases hb : f.val ∈ bonds G S T
  · exact (registered_bond T (addArrival hd a e he) k b f hb).trans
      (registered_bond T e k _ f hb).symm
  by_cases ho : f ∈ Set.range e
  · obtain ⟨i,rfl⟩ := ho
    have h' := registered_input T (addArrival hd a e he) k b (.inr i) hb
    exact h'.trans (registered_input T e k (fun j ↦ b (.inr j)) i hb).symm
  refine Eq.trans ?_ (registered_else T e k _ f hb ho).symm
  refine registered_else _ _ _ _ _ hb ?_
  rintro ⟨⟨_⟩ | i,hi⟩
  · exact h (congrArg Subtype.val hi.symm)
  · exact ho ⟨i,hi⟩

theorem arrival_labels (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (a : Seam G R S) (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T))
    (k : Records G 7 S T) (b : LabelsOf (Unit ⊕ I) 7) :
    registered T (addArrival hd a e he) k b =
      deposit a (registered T e) k (b (.inl ()), fun i ↦ b (.inr i)) := by
  funext f
  rw [deposit]
  by_cases h : f.val = a.val
  · have h' : f = addArrival hd a e he (.inl ()) := Subtype.ext h
    rw [ite_eq_left h, h']
    exact registered_input T (addArrival hd a e he) k b (.inl ()) (cross_prior hr hs hd a.property)
  rw [ite_eq_right h]
  refine (old_labels hd a e he k b f h).trans ?_
  by_cases hh : Cross R S f.val
  · rw [ite_eq_left hh]
    exact registered_clear hs hr hd.symm e he k (fun i ↦ b (.inr i)) f (cross_reverse hd hh)
  · rw [ite_eq_right hh]

end PEPSProofs.ReadoutBorn.SevenBoundary

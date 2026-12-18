import PEPSProofs.CheckerboardSevenRouteArrival

/-! Reassemble the closed and pending labels on disjoint subgraphs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I J N : Type*}

theorem labels_outside {A : Finset V} (T : Finset V)
    (E : N ↪ Rim G A) (e : I ↪ Rim G R) (u : I → N)
    (hu : ∀ i, (E (u i)).val = (e i).val)
    (k : Records G 7 A T) (l : Records G 7 R T) (b : LabelsOf N 7)
    (a : Rim G A) (r : Rim G R) (ha : a.val ∉ bonds G A T) (hr : r.val ∉ bonds G R T)
    (he : a.val = r.val) (ho : ∀ n, E n = a → n ∈ Set.range u) :
    registered T E k b a = registered T e l (b ∘ u) r := by
  by_cases h : a ∈ Set.range E
  · obtain ⟨n,hn⟩ := h
    obtain ⟨i,rfl⟩ := ho n hn
    have h' : e i = r := Subtype.ext ((hu i).symm.trans ((congrArg Subtype.val hn).trans he))
    subst a r
    rw [registered_input _ _ _ _ _ ha, registered_input _ _ _ _ _ hr]
    rfl
  rw [registered_else T E k b a ha h]
  symm
  refine registered_else _ _ _ _ _ hr ?_
  rintro ⟨i,rfl⟩
  exact h ⟨u i,Subtype.ext ((hu i).trans he.symm)⟩

structure Aligned (E : N ↪ Rim G (R ∪ S)) (e : I ↪ Rim G R) (f : J ↪ Rim G S)
    (p : I ⊕ J ≃ N) : Prop where
  left : ∀ i, (E (p (.inl i))).val = (e i).val
  right : ∀ j, (E (p (.inr j))).val = (f j).val

theorem aligned_labels (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    {E : N ↪ Rim G (R ∪ S)} {e : I ↪ Rim G R} {f : J ↪ Rim G S}
    {p : I ⊕ J ≃ N} (hp : Aligned E e f p)
    (k : Records G 7 R T) (l : Records G 7 S T) (b : LabelsOf N 7) :
    registered T E (packRecords hr hs hd (k,l)) b =
      merge (registered T e) (registered T f) (k,l) (splitLabels p b) := by
  funext a
  have hu : a.val ∈ bonds G (R ∪ S) T ↔ a.val ∈ bonds G R T ∨ a.val ∈ bonds G S T := by
    rw [bonds_union, Finset.mem_union]
  by_cases h : a.val ∈ bonds G (R ∪ S) T
  · rw [registered_bond _ _ _ _ _ h]
    rcases hu.mp h with h' | h'
    · rw [pack_left hr hs hd _ _ h', merge, combine, dite_eq_left (bonds_rim hr h')]
      exact (registered_bond T e k _ ⟨a.val,bonds_rim hr h'⟩ h').symm
    · rw [pack_right hr hs hd _ _ h', merge, combine, dite_eq_right
        (sides_unique hd a.property (bonds_rim hs h'))]
      exact (registered_bond T f l _ ⟨a.val,bonds_rim hs h'⟩ h').symm
  rw [merge, combine]
  split
  · rename_i ha
    refine labels_outside T E e (fun i ↦ p (.inl i)) hp.left _ k b a ⟨a.val,ha⟩ h
      (fun hx ↦ h (hu.mpr (.inl hx))) rfl ?_
    intro n hn
    obtain ⟨i | j,rfl⟩ := p.surjective n
    · exact ⟨i,rfl⟩
    have h' : a.val = (f j).val := (congrArg Subtype.val hn.symm).trans (hp.right j)
    exact (sides_unique hd a.property (h'.symm ▸ (f j).property) ha).elim
  · rename_i ha
    refine labels_outside T E f (fun j ↦ p (.inr j)) hp.right _ l b a
      ⟨a.val,(outer_sides a.property).resolve_left ha⟩ h
      (fun hx ↦ h (hu.mpr (.inr hx))) rfl ?_
    intro n hn
    obtain ⟨i | j,rfl⟩ := p.surjective n
    · have h' : a.val = (e i).val := (congrArg Subtype.val hn.symm).trans (hp.left i)
      exact (ha (h'.symm ▸ (e i).property)).elim
    exact ⟨j,rfl⟩

variable [Fintype I] [Fintype J] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq N]

theorem aligned_integral (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    {E : N ↪ Rim G (R ∪ S)} {e : I ↪ Rim G R} {f : J ↪ Rim G S}
    {p : I ⊕ J ≃ N} (hp : Aligned E e f p)
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T E h U = ∫⁻ y, ∫⁻ x, moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge (registered T e) (registered T f)))
        (scaleAt 7 (powers G R T + (bonds G R S).card) * scaleAt 7 (powers G S T))
        (effectWeight 0 h) U)
      (8 / 3) (attach (family y) (family x)) ∂familyLaw I ∂familyLaw J := by
  rw [← scaleAt_union hr hs hd]
  refine stocked_split E p (packRecords hr hs hd).symm _ ?_ h U
  intro i j
  obtain ⟨⟨k,l⟩,rfl⟩ := (packRecords hr hs hd).surjective i
  rw [Equiv.symm_apply_apply]
  exact aligned_labels hr hs hd hp k l j

theorem aligned_front {v : V} (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {E : N ↪ Rim G ({v} ∪ S)} {e : I ↪ Rim G {v}} {f : J ↪ Rim G S}
    {p : I ⊕ J ≃ N} (hp : Aligned E e f p) (h : V → Option (Fin 2)) :
    stockedPair T E h = frontPair T e (registered T f) (scaleAt 7 (powers G S T)) h
      Finset.univ Finset.univ (familyLaw J) (fun _ ↦ 1) family := by
  rw [stockedPair, aligned_integral hr hs hd hp, aligned_integral hr hs hd hp]
  simp only [frontPair,pointLaunch,one_mul]

end PEPSProofs.ReadoutBorn.SevenBoundary

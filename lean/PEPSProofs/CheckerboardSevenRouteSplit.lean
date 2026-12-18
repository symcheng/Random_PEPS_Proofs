import PEPSProofs.CheckerboardSevenRouteEmpty

/-! Partition incoming edges by their recipient in the original open boundary. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
  {p : V → ℕ} {E : N ↪ Rim G (R ∪ S)} {e : I ↪ Rim G R} {f : J ↪ Rim G S}
  {c : I ⊕ J ≃ N}

omit [Fintype V] [Fintype N] in
theorem aligned_exists (E : N ↪ Rim G (R ∪ S)) :
    ∃ (P : N → Prop) (e : Subtype P ↪ Rim G R) (f : {n // ¬P n} ↪ Rim G S)
      (c : Subtype P ⊕ {n // ¬P n} ≃ N), Aligned E e f c := by
  classical
  let P := fun n ↦ IsRegionBoundaryEdge R (E n).val
  let e : Subtype P ↪ Rim G R := ⟨fun i ↦ ⟨(E i.val).val,i.property⟩,
    fun _ _ h ↦ Subtype.ext (E.injective (Subtype.ext (congrArg (fun a : Rim G R ↦ a.val) h)))⟩
  let f : {n // ¬P n} ↪ Rim G S := ⟨fun j ↦ ⟨(E j.val).val,
    (outer_sides (E j.val).property).resolve_left j.property⟩,
    fun _ _ h ↦ Subtype.ext (E.injective (Subtype.ext (congrArg (fun a : Rim G S ↦ a.val) h)))⟩
  exact ⟨P,e,f,Equiv.sumCompl P,fun _ ↦ rfl,fun _ ↦ rfl⟩

omit [Fintype I] [Fintype J] in
theorem aligned_clear (hd : Disjoint R S) (ha : Aligned E e f c) (he : Accounts T E p) :
    (∀ i, (e i).val ∉ bonds G R (S ∪ T)) ∧ (∀ j, (f j).val ∉ bonds G S (R ∪ T)) := by
  have H (n : N) : (E n).val ∉ bonds G R (S ∪ T) ∧ (E n).val ∉ bonds G S (R ∪ T) := by
    have ho := (E n).property
    have hu := he.1 n
    have h₁ := @Finset.disjoint_left.mp hd (E n).val.val.1
    have h₂ := @Finset.disjoint_left.mp hd (E n).val.val.2
    simp only [IsRegionBoundaryEdge, mem_bonds, Finset.mem_union] at *
    tauto
  exact ⟨fun i ↦ (ha.left i) ▸ (H (c (.inl i))).1,fun j ↦ (ha.right j) ▸ (H (c (.inr j))).2⟩

omit [Fintype V] in
theorem aligned_count (ha : Aligned E e f c) (v : V) :
    incomingCount E v = incomingCount e v + incomingCount f v := by
  unfold incomingCount
  rw [← c.sum_comp, Fintype.sum_sum_type]
  simp only [ha.left,ha.right]

theorem count_away (hd : Disjoint R S) (hf : ∀ j, (f j).val ∉ bonds G S (R ∪ T))
    {v : V} (hv : v ∈ R) : incomingCount f v = 0 := by
  have hn := Finset.disjoint_left.mp hd hv
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
  have hu := hf j
  have ho := (f j).property
  simp only [mem_bonds, IsRegionBoundaryEdge, Finset.mem_union] at hu ho
  rintro (rfl | rfl) <;> tauto

theorem aligned_accounts (hd : Disjoint R S) (ha : Aligned E e f c) (he : Accounts T E p) :
    Accounts (S ∪ T) e p ∧ Accounts (R ∪ T) f p := by
  obtain ⟨hl,hr⟩ := aligned_clear hd ha he
  refine ⟨⟨hl,fun v hv ↦ ?_⟩,⟨hr,fun v hv ↦ ?_⟩⟩
  · have h := he.2 v (Finset.mem_union_left _ hv)
    rwa [aligned_count ha, count_away hd hr hv, add_zero] at h
  · have h := he.2 v (Finset.mem_union_right _ hv)
    rwa [aligned_count ha, count_away hd.symm hl hv, zero_add] at h

theorem accounts_drop (hf : Accounts (R ∪ T) f p) : Accounts T f p := by
  refine ⟨fun j hj ↦ hf.1 j ?_,hf.2⟩
  rw [bonds_rev, bonds_union, bonds_rev G T S]
  exact Finset.mem_union_right _ hj

theorem singleton_count {v : V} {d : I ↪ Rim G {v}} (he : Accounts T d p) :
    Fintype.card I = p v := by
  rw [← he.2 v (Finset.mem_singleton_self v), incomingCount]
  have hh (i : I) : hits (d i).val v = 1 := by
    apply ite_eq_left
    simpa [IsRegionIncidentEdge] using isRegionBoundaryEdge_touches {v} (d i).property
  simp [hh]

theorem dimer_restrict {x y : V} (hd : Disjoint ({y} : Finset V) {x})
    {d : I ↪ Rim G ({y} ∪ {x})} (he : Accounts T d p) (hy : p y = 0) :
    ∃ g : I ↪ Rim G {x}, (∀ t, (d t).val = (g t).val) ∧ Accounts ({y} ∪ T) g p := by
  have hl := (he.2 y (by simp)).trans hy
  have hn (i : I) : IsRegionBoundaryEdge {x} (d i).val := by
    refine (outer_sides (d i).property).resolve_left fun h ↦ ?_
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hl i
      (Finset.mem_univ i)
    have hh : hits (d i).val y = 1 := by
      apply ite_eq_left
      simpa [IsRegionIncidentEdge] using isRegionBoundaryEdge_touches {y} h
    exact Nat.one_ne_zero (hh.symm.trans hi)
  let g : I ↪ Rim G {x} := ⟨fun i ↦ ⟨(d i).val,hn i⟩,fun _ _ h ↦ d.injective
    (Subtype.ext (congrArg (fun t : Rim G {x} ↦ t.val) h))⟩
  have ha : Aligned d (noInputs G {y}) g (Equiv.emptySum Empty I) :=
    ⟨fun i ↦ i.elim,fun _ ↦ rfl⟩
  exact ⟨g,fun _ ↦ rfl,(aligned_accounts hd ha he).2⟩

end PEPSProofs.ReadoutBorn.SevenBoundary

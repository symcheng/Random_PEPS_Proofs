import PEPSProofs.AmplitudeFinitePowersPatches
import PEPSProofs.AmplitudeFinitePowersPartition

/-! Factorization of the actual hard-core polynomial on two nonadjacent regions. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph

@[to_additive]
theorem prod_componentPatch {V M : Type*} [CommMonoid M] (G : SimpleGraph V)
    (A : Finset V) (f : Finset V → M) :
    letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
    ∏ c, f (componentPatch G A c) = ∏ U ∈ patches G A, f U := by
  classical
  let : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  refine Finset.prod_bij (fun c _ ↦ componentPatch G A c) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun c _ ↦ Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  · exact fun _ _ _ _ h ↦ componentPatch_injective G A h
  · intro U hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨c, hc, rfl⟩

variable {V : Type*} [Fintype V]

theorem familyWeight_patches (G : SimpleGraph V) (w : Finset V → ℕ) (A : Finset V) :
    familyWeight G w A = ∑ U ∈ patches G A, w U := by
  exact sum_componentPatch G A w

theorem familyVariables_patches (G : SimpleGraph V) (A : Finset V) :
    familyVariables G A = ∏ U ∈ patches G A, MvPolynomial.X U := by
  exact prod_componentPatch G A MvPolynomial.X

section

variable [DecidableEq V] {G : SimpleGraph V} {A B U : Finset V}

theorem familyTerm_union (w : Finset V → ℕ) (hd : Disjoint A B) (hn : NoCross G A B) :
    Polynomial.monomial (familyWeight G w (A ∪ B)) (familyVariables G (A ∪ B)) =
      Polynomial.monomial (familyWeight G w A) (familyVariables G A) *
      Polynomial.monomial (familyWeight G w B) (familyVariables G B) := by
  simp only [familyWeight_patches, familyVariables_patches, hn.patches_union,
    Finset.sum_union (patches_disjoint hd), Finset.prod_union (patches_disjoint hd),
    Polynomial.monomial_mul_monomial]

omit [Fintype V] in
theorem noIsolated_union (hA : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y)
    (hB : ∀ x ∈ B, ∃ y ∈ B, G.Adj x y) :
    ∀ x ∈ A ∪ B, ∃ y ∈ A ∪ B, G.Adj x y := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, e⟩ := hA x h
    exact ⟨y, Finset.mem_union_left _ hy, e⟩
  · obtain ⟨y, hy, e⟩ := hB x h
    exact ⟨y, Finset.mem_union_right _ hy, e⟩

omit [Fintype V] in
theorem NoCross.noIsolated_inter (hn : NoCross G A B) (hs : U ⊆ A ∪ B)
    (h : ∀ x ∈ U, ∃ y ∈ U, G.Adj x y) :
    ∀ x ∈ U ∩ A, ∃ y ∈ U ∩ A, G.Adj x y := by
  intro x hx
  obtain ⟨hu, ha⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, e⟩ := h x hu
  exact ⟨y, Finset.mem_inter.mpr ⟨hy, hn.closed x ha y (hs hy) e⟩, e⟩

end

variable [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}

theorem hardCore_union (w : Finset V → ℕ) (hd : Disjoint A B) (hn : NoCross G A B) :
    hardCore G (A ∪ B) w = hardCore G A w * hardCore G B w := by
  unfold hardCore
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ ↦ p.1 ∪ p.2) (fun T _ ↦ (T ∩ A, T ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset_union hp.1.1 hp.2.1, noIsolated_union hp.1.2 hp.2.2⟩
  · intro T ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    exact ⟨⟨Finset.inter_subset_right, hn.noIsolated_inter ht.1 ht.2⟩,
      Finset.inter_subset_right, hn.symm.noIsolated_inter (Finset.union_comm A B ▸ ht.1) ht.2⟩
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    have h₁ := Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1.1)
    have h₂ := Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2.1)
    simp only [Finset.union_inter_distrib_right, h₁, h₂, Finset.inter_eq_left.mpr hp.1.1,
      Finset.inter_eq_left.mpr hp.2.1, Finset.union_empty, Finset.empty_union]
  · intro T ht
    rw [← Finset.inter_union_distrib_left,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)]
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    exact (familyTerm_union w (hd.mono hp.1.1 hp.2.1)
      (fun x hx y hy ↦ hn x (hp.1.1 hx) y (hp.2.1 hy))).symm

end PEPSProofs.AmplitudeFinitePowers

import PEPSProofs.AmplitudeFinitePowersPatches
import PEPSProofs.ReadoutContourCountFiniteDDilationStep

/-! The marked-bond selection rule in ext:sec:checkerboardsixprofiles, also
used in ext:thm:checkerboardseven. The root is forced active. H may be smaller
than the full closed neighborhood. A marked bond is represented by its ordered
endpoints, so the selection rule also works without a symmetry hypothesis. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

variable {V : Type*} [Fintype V]

/-- A stable set contains the root and is closed under both growth rules. -/
def Stable (H : Finset V → Finset V) (M : V → V → Prop) (r : V) (A T : Finset V) : Prop :=
  r ∈ T ∧ ∀ y ∈ A, y ∈ H T ∨ (∃ x ∈ T, M x y) → y ∈ T

def cluster (H : Finset V → Finset V) (M : V → V → Prop) (r : V) (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ ∀ T, Stable H M r A T → x ∈ T

variable {H : Finset V → Finset V} {M : V → V → Prop} {r : V} {A S T : Finset V}

theorem cluster_le (ht : Stable H M r A T) : cluster H M r A ⊆ T := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).2 T ht

theorem cluster_stable (hH : Monotone H) : Stable H M r A (cluster H M r A) := by
  classical
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ht ↦ ht.1⟩
  intro y hy h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun T ht ↦ ht.2 y hy ?_⟩
  rcases h with hh | ⟨x, hx, hm⟩
  · exact Or.inl (hH (cluster_le ht) hh)
  · exact Or.inr ⟨x, cluster_le ht hx, hm⟩

theorem cluster_subset (hr : r ∈ A) : cluster H M r A ⊆ A := by
  exact cluster_le ⟨hr, fun _ hy _ ↦ hy⟩

theorem cluster_mono (hH : Monotone H) (h : A ⊆ S) :
    cluster H M r A ⊆ cluster H M r S := by
  have hs : Stable H M r S (cluster H M r S) := cluster_stable hH
  exact cluster_le ⟨hs.1, fun y hy ↦ hs.2 y (h hy)⟩

/-- The selected vertices alone regenerate the cluster. -/
theorem cluster_internal (hH : Monotone H) (h : cluster H M r A = S) :
    cluster H M r S = S := by
  have hs : Stable H M r A S := h ▸ cluster_stable hH
  have hi : Stable H M r S (cluster H M r S) := cluster_stable hH
  have hsub : cluster H M r S ⊆ S := cluster_subset hs.1
  refine Finset.Subset.antisymm hsub ?_
  refine (le_of_eq h.symm).trans (cluster_le ?_)
  refine ⟨hi.1, fun y hy hit ↦ hi.2 y (hs.2 y hy ?_) hit⟩
  rcases hit with hy | ⟨x, hx, hm⟩
  · exact Or.inl (hH hsub hy)
  · exact Or.inr ⟨x, hsub hx, hm⟩

variable [DecidableEq V]

/-- Three tests from main.tex lines 9237–9242. Every marked end is active.
The internal test includes membership of the selected sites in the active mask. -/
theorem selected_iff (hH : Monotone H) (he : S ⊆ H S) (hr : r ∈ A)
    (hm : ∀ x y, M x y → y ∈ A) :
    cluster H M r A = S ↔
      (S ⊆ A ∧ cluster H M r S = S) ∧ A ∩ H S ⊆ S ∧
        ∀ x ∈ S, ∀ y, M x y → y ∈ H S := by
  constructor
  · intro h
    have hs : Stable H M r A S := h ▸ cluster_stable hH
    refine ⟨⟨h ▸ cluster_subset hr, cluster_internal hH h⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨ha, hh⟩ := Finset.mem_inter.mp hy
      exact hs.2 y ha (Or.inl hh)
    · intro x hx y hxy
      exact he (hs.2 y (hm x y hxy) (Or.inr ⟨x, hx, hxy⟩))
  rintro ⟨⟨ha, hi⟩, ho, hb⟩
  have hs : Stable H M r S S := by
    simpa only [hi] using (cluster_stable (M := M) (r := r) (A := S) hH)
  refine Finset.Subset.antisymm (cluster_le ⟨hs.1, ?_⟩) ((le_of_eq hi.symm).trans (cluster_mono hH ha))
  intro y hy hit
  refine ho (Finset.mem_inter.mpr ⟨hy, ?_⟩)
  rcases hit with hh | ⟨x, hx, hxy⟩
  · exact hh
  · exact hb x hx y hxy

omit [DecidableEq V] in
/-- The internal test only examines bonds within the proposed support. -/
theorem internal_congr (hH : Monotone H) {N : V → V → Prop}
    (h : cluster H M r S = S) (he : ∀ x ∈ S, ∀ y ∈ S, M x y → N x y) :
    cluster H N r S = S := by
  have hm : Stable H M r S (cluster H M r S) := cluster_stable hH
  have hn : Stable H N r S (cluster H N r S) := cluster_stable hH
  have hs : cluster H N r S ⊆ S := cluster_subset (h ▸ hm.1)
  refine Finset.Subset.antisymm hs ((le_of_eq h.symm).trans (cluster_le ⟨hn.1, ?_⟩))
  intro y hy hit
  apply hn.2 y hy
  rcases hit with hh | ⟨x, hx, hxy⟩
  · exact Or.inl hh
  · exact Or.inr ⟨x, hx, he x (hs hx) y hy hxy⟩

/-- Changes outside the halo are immaterial. The bonds starting in S
keep their marked status, as happens under exchange of the two labels. -/
theorem selected_congr (hH : Monotone H) (he : S ⊆ H S) (hr : r ∈ A)
    (hm : ∀ x y, M x y → y ∈ A) (hs : cluster H M r A = S)
    {B : Finset V} {N : V → V → Prop} (hb : B ∩ H S = A ∩ H S)
    (hn : ∀ x ∈ S, ∀ y, N x y ↔ M x y) :
    cluster H N r B = S := by
  obtain ⟨⟨ha, hi⟩, ho, hu⟩ := (selected_iff hH he hr hm).mp hs
  have hsub : S ⊆ B := by
    intro x hx
    have hx' : x ∈ B ∩ H S := hb.symm ▸ Finset.mem_inter.mpr ⟨ha hx, he hx⟩
    exact (Finset.mem_inter.mp hx').1
  have hi' : cluster H N r S = S :=
    internal_congr hH hi (fun x hx y _ ↦ (hn x hx y).mpr)
  have hs' : Stable H M r A S := hs ▸ cluster_stable hH
  refine Finset.Subset.antisymm (cluster_le ⟨hs'.1, ?_⟩)
    ((le_of_eq hi'.symm).trans (cluster_mono hH hsub))
  intro y hy hit
  apply ho
  rw [← hb]
  refine Finset.mem_inter.mpr ⟨hy, ?_⟩
  rcases hit with h | ⟨x, hx, hxy⟩
  · exact h
  · exact hu x hx y ((hn x hx y).mp hxy)

open PEPSProofs.AmplitudeFinitePowers in
/-- A growth rule that adds only neighbors produces a connected support. -/
theorem cluster_connected (G : SimpleGraph V) [DecidableRel G.Adj] (hH : Monotone H)
    (hn : ∀ T, H T ⊆ closedSupportNeighborhood G T)
    (hm : ∀ x y, M x y → G.Adj x y) :
    (G.induce (cluster H M r A : Set V)).Connected := by
  let F := cluster H M r A
  have hf : Stable H M r A F := cluster_stable hH
  let C := (G.induce (F : Set V)).connectedComponentMk ⟨r, hf.1⟩
  let U := componentPatch G F C
  have hu : U ⊆ F := componentPatch_subset C
  have hs : F ⊆ U := by
    refine cluster_le ⟨mem_componentPatch.mpr ⟨hf.1, rfl⟩, ?_⟩
    intro y hy hit
    have hyF : y ∈ F := by
      apply hf.2 y hy
      rcases hit with hh | ⟨x, hx, hxy⟩
      · exact Or.inl (hH hu hh)
      · exact Or.inr ⟨x, hu hx, hxy⟩
    rcases hit with hh | ⟨x, hx, hxy⟩
    · rcases (mem_closedSupportNeighborhood_iff G).mp (hn U hh) with h | ⟨x, hx, hxy⟩
      · exact h
      · exact componentPatch_closed C x hx y hyF hxy
    · exact componentPatch_closed C x hx y hyF (hm x y hxy)
  change (G.induce (F : Set V)).Connected
  rw [Finset.Subset.antisymm hs hu]
  exact componentPatch_connected C

theorem halo_inter (hH : Monotone H) (he : S ⊆ H S) (hr : r ∈ A)
    (hm : ∀ x y, M x y → y ∈ A) (hs : cluster H M r A = S) :
    A ∩ H S = S := by
  obtain ⟨⟨ha, _⟩, ho, _⟩ := (selected_iff hH he hr hm).mp hs
  exact Finset.Subset.antisymm ho (Finset.subset_inter ha he)

/-- At fixed bond flags the selection test leaves every exterior mask free.
A weight may separately vanish for masks incompatible with exterior labels. -/
theorem mask_iff (hH : Monotone H) (he : S ⊆ H S) (hr : r ∈ A)
    (hm : ∀ x y, M x y → y ∈ A) (hs : cluster H M r A = S) (B : Finset V) :
    (r ∈ B ∧ cluster H M r B = S) ↔ B ∩ H S = S := by
  have ha := halo_inter hH he hr hm hs
  constructor
  · rintro ⟨hb, hb'⟩
    have ht : Stable H M r B S := hb' ▸ cluster_stable hH
    refine Finset.Subset.antisymm ?_ (Finset.subset_inter (hb' ▸ cluster_subset hb) he)
    intro y hy
    obtain ⟨hyb, hyh⟩ := Finset.mem_inter.mp hy
    exact ht.2 y hyb (Or.inl hyh)
  intro hb
  have ht : Stable H M r A S := hs ▸ cluster_stable hH
  refine ⟨?_, selected_congr hH he hr hm hs (hb.trans ha.symm) (fun _ _ _ ↦ Iff.rfl)⟩
  exact (Finset.mem_inter.mp (show r ∈ B ∩ H S from hb.symm ▸ ht.1)).1

/-- Sum the entire fiber by a single subset of the complement of H(S).
In particular the vertices in the closed neighborhood outside H(S) are retained. -/
theorem sum_masks {R : Type*} [AddCommMonoid R] (hH : Monotone H) (he : S ⊆ H S) (hr : r ∈ A)
    (hm : ∀ x y, M x y → y ∈ A) (hs : cluster H M r A = S) (f : Finset V → R) :
    ∑ B ∈ Finset.univ.filter (fun B : Finset V ↦ r ∈ B ∧ cluster H M r B = S), f B =
      ∑ E ∈ (Finset.univ \ H S).powerset, f (S ∪ E) := by
  simp_rw [mask_iff hH he hr hm hs]
  have restore (B : Finset V) (hb : B ∩ H S = S) : S ∪ (B \ H S) = B := by
    rw [Finset.union_comm]
    simpa only [hb] using Finset.sdiff_union_inter B (H S)
  refine Finset.sum_bij' (fun B _ ↦ B \ H S) (fun E _ ↦ S ∪ E) ?_ ?_ ?_ ?_ ?_
  · intro B _
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ B) (Finset.Subset.refl _))
  · intro E hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := Finset.mem_powerset.mp hE
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h', hx⟩ ↦ h'.resolve_right (fun hx' ↦ (Finset.mem_sdiff.mp (h hx')).2 hx),
      fun hx ↦ ⟨Or.inl hx, he hx⟩⟩
  · intro B hB
    exact restore B (Finset.mem_filter.mp hB).2
  · intro E hE
    have h := Finset.mem_powerset.mp hE
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h', hx⟩ ↦ h'.resolve_left (fun hx' ↦ hx (he hx')),
      fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (h hx)).2⟩⟩
  · intro B hB
    exact congrArg f (restore B (Finset.mem_filter.mp hB).2).symm

end PEPSProofs.ReadoutBorn.CheckerboardSeven

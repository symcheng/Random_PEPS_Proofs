import PEPSProofs.ReadoutDeletionOrder
import PEPSProofs.ReadoutSeedPathRegisters

/-! In a triangle-free graph, the first three sites of a rooted order are
the actual path seed. The surviving steps keep their original closed-leg
witnesses and charges. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {D : ℕ}

omit [Fintype V] in
private theorem rootedPeeling_contains_root {r : V} {R : Finset V} {k : ℕ}
    (p : RootedPeeling H r R k) : r ∈ R := by
  induction p with
  | root => simp
  | append _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

omit [Fintype V] in
private theorem rootedPeeling_first_two {r : V} {R : Finset V} {k : ℕ}
    (p : RootedPeeling H r R k) (hR : R.card = 2) :
    ∃ u, r ≠ u ∧ H.Adj r u ∧ R = {r, u} := by
  cases p with
  | root => simp at hR
  | @append Q k u p hu hpos hle =>
      have hQ : Q.card = 1 := by rwa [Finset.card_insert_of_notMem hu, Nat.add_right_cancel_iff] at hR
      have hr := rootedPeeling_contains_root p
      have hQ' : Q = {r} := by
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simp [hQ])
      have hru : r ≠ u := fun h ↦ hu (h ▸ hr)
      have hAdj : H.Adj u r := by
        rw [hQ', supportDegree, Finset.filter_singleton] at hpos
        by_contra h
        simp [h] at hpos
      exact ⟨u, hru, hAdj.symm, by rw [hQ']; ext x; simp [or_comm]⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem seedPath_from_third (hHG : H ≤ G)
    (hTriangle : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {r : V} {R : Finset V} {k : ℕ} (p : RootedPeeling H r R k) (hR : R.card = 2)
    {v : V} (hv : v ∉ R) (hp : 0 < supportDegree H R v) :
    ∃ P : SeedGraphPath (G := G), P.sites = insert v R := by
  obtain ⟨u, hru, hEdge, hR'⟩ := rootedPeeling_first_two p hR
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
  obtain ⟨haR, hAdj⟩ := Finset.mem_filter.mp ha
  have hne_r : r ≠ v := fun h ↦ hv (h ▸ rootedPeeling_contains_root p)
  have hne_u : u ≠ v := fun h ↦ hv (h ▸ (hR'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
  rw [hR'] at haR
  simp only [Finset.mem_insert, Finset.mem_singleton] at haR
  rcases haR with he | he
  · have hAdj' : H.Adj v r := he ▸ hAdj
    let P : SeedGraphPath (G := G) :=
      ⟨u, r, v, hHG hEdge.symm, hHG hAdj'.symm, hne_u, hTriangle _ _ _ (hHG hEdge.symm) (hHG hAdj'.symm)⟩
    refine ⟨P, ?_⟩
    rw [hR']
    change ({u, r, v} : Finset V) = {v, r, u}
    ext x
    simp [or_left_comm, or_comm]
  · have hAdj' : H.Adj v u := he ▸ hAdj
    let P : SeedGraphPath (G := G) :=
      ⟨r, u, v, hHG hEdge, hHG hAdj'.symm, hne_r, hTriangle _ _ _ (hHG hEdge) (hHG hAdj'.symm)⟩
    refine ⟨P, ?_⟩
    rw [hR']
    change ({r, u, v} : Finset V) = {v, r, u}
    ext x
    simp [or_left_comm, or_comm]

/-- The first three vertices of the original order are grouped into one
path. The subsequent closed-leg counts are no larger than those in the
given opened support. -/
theorem seedDeletionPlan_of_rootedPeeling (hHG : H ≤ G)
    (hTriangle : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {r : V} {R : Finset V} {k : ℕ} (p : RootedPeeling H r R k) (hR : 3 ≤ R.card) (hD : 5 ≤ D) :
    ∃ P : SeedGraphPath (G := G), P.sites ⊆ R ∧
      ∃ plan : NativeDeletionPlan G D (Finset.univ \ P.sites) (Finset.univ \ R),
        plan.oneLegCount ≤ k ∧ plan.siteCount ≤ R.card - 3 := by
  induction p with
  | root => simp at hR
  | @append R k v p hv hpos hle ih =>
      have hc : 2 ≤ R.card := by rwa [Finset.card_insert_of_notMem hv, Nat.succ_le_succ_iff] at hR
      by_cases hr' : 3 ≤ R.card
      · obtain ⟨P, hP, plan, hk, hn⟩ := ih hr'
        have hQ : ((Finset.univ : Finset V) \ P.sites) \ R = Finset.univ \ R :=
          by rw [_root_.sdiff_sdiff, sup_eq_right.mpr hP]
        have hSub : P.sites ⊆ insert v R := hP.trans (Finset.subset_insert _ _)
        have hQ' : ((Finset.univ : Finset V) \ P.sites) \ insert v R = Finset.univ \ insert v R :=
          by rw [_root_.sdiff_sdiff, sup_eq_right.mpr hSub]
        let plan0 : NativeDeletionPlan G D (Finset.univ \ P.sites)
            ((Finset.univ \ P.sites) \ R) := hQ.symm ▸ plan
        have hk0 : plan0.oneLegCount = plan.oneLegCount := by
          exact plan.oneLegCount_cast_end hQ.symm
        have hn0 : plan0.siteCount = plan.siteCount := by
          exact plan.siteCount_cast_end hQ.symm
        obtain ⟨plan', hc, hs⟩ := deletionPlan_extend hHG hv hpos hD plan0
        rw [hk0] at hc
        rw [hn0] at hs
        refine ⟨P, hSub, ?_⟩
        rw [← hQ']
        refine ⟨plan', hc.trans (Nat.add_le_add_right hk _), ?_⟩
        rw [Finset.card_insert_of_notMem hv]
        omega
      · obtain ⟨P, he⟩ := seedPath_from_third hHG hTriangle p (by omega) hv hpos
        refine ⟨P, he ▸ (fun _ h ↦ h), ?_⟩
        rw [← he]
        exact ⟨.stop _, by simp [NativeDeletionPlan.oneLegCount, NativeDeletionPlan.siteCount]⟩

end PEPSProofs.ReadoutBorn

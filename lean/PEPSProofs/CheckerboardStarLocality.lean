import PEPSProofs.CheckerboardStarGeometry

/-! A matrix deletion only changes the profiles of the root and its
ordinary input neighbors. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A remote spectator's profile is identical in every matrix child. -/
theorem profile_eraseRoot_keep_of_not_adj (c : Cut G) (x y : V) (hy : y ≠ x)
    (hAdj : ¬ G.Adj y x) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    (c.eraseRoot x J hJ true).profile y = c.profile y := by
  have hyJ : y ∉ J := fun h ↦
    hAdj (((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp (hJ h)).1).symm)
  simp [profile, c.selectedAt_eraseRoot, c.cutNeighbors_eraseRoot, hy, hAdj, hyJ]

/-- On active vertices other than the root, local data determines how the
matrix child updates both profile counts. -/
theorem profile_eraseRoot_keep (c : Cut G) (x y : V) (hx : x ∉ c.removed) (hy : y ≠ x)
    (hLive : y ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    (c.eraseRoot x J hJ true).profile y =
      if y ∈ J then ((c.profile y).1 + 1, (c.profile y).2)
      else if G.Adj y x then ((c.profile y).1, (c.profile y).2 + 1)
      else c.profile y := by
  by_cases hAdj : G.Adj y x
  · have hFresh : y ∈ c.freshNeighbors x :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hAdj.symm, hLive⟩
    simpa only [hAdj, ite_true] using c.profile_eraseRoot_matrix_in_fresh x J hJ hx hFresh
  · have hyJ : y ∉ J := fun h ↦
      hAdj (((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp (hJ h)).1).symm)
    simpa only [hyJ, hAdj, ite_false] using c.profile_eraseRoot_keep_of_not_adj x y hy hAdj J hJ

/-- Remote profile prices form a single reusable multiset for all matrix
children. Counting multiplicities preserves the input to sorted rounding. -/
theorem matrix_prices_split (c : Cut G) (x : V) (S : Finset V) (hx : x ∉ S)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) {A : Type*} (p : V → Profile → A) :
    S.val.map (fun y ↦ p y ((c.eraseRoot x J hJ true).profile y)) =
      (S.filter fun y ↦ G.Adj y x).val.map (fun y ↦ p y ((c.eraseRoot x J hJ true).profile y)) +
      (S.filter fun y ↦ ¬G.Adj y x).val.map (fun y ↦ p y (c.profile y)) := by
  rw [Finset.filter_val, Finset.filter_val]
  conv_lhs => rw [← Multiset.filter_add_not (fun y ↦ G.Adj y x) S.val, Multiset.map_add]
  congr 1
  refine Multiset.map_congr rfl fun y hy ↦ ?_
  obtain ⟨hyS, hAdj⟩ := Multiset.mem_filter.mp hy
  have hyx : y ≠ x := fun h ↦ hx (h ▸ hyS)
  rw [c.profile_eraseRoot_keep_of_not_adj x y hyx hAdj J hJ]

end PEPSProofs.FrontierFive.Cut

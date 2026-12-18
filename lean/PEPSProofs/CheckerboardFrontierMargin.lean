import PEPSProofs.FrontierInduction

/-! The common neighborhood in the checkerboard induction contains every
selected endpoint and its available layers in the actual cut. Deleting
a selected root spends one layer for either choice of child. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every site outside the common region lies beyond distance `r` from
each selected endpoint. -/
def FrontierWithin (c : Cut G) (region : Finset V) (r : ℕ) : Prop :=
  ∀ w ∉ region, c.Far w (r + 1)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem frontierWithin_iff (c : Cut G) (region : Finset V) (r : ℕ) :
    c.FrontierWithin region r ↔
    ∀ e ∈ c.selected, ∀ w, G.dist w e.1 ≤ r → w ∈ region := by
  constructor
  · intro h e he w hw
    by_contra hOutside
    have := h w hOutside e he
    omega
  · intro h w hw e he
    by_contra hFar
    exact hw (h e he w (by omega))

theorem FrontierWithin.root_mem {c : Cut G} {region : Finset V} {r : ℕ}
    (h : c.FrontierWithin region r) {x : V} (hx : 0 < (c.profile x).1) : x ∈ region := by
  by_contra hxOutside
  have hFar := root_far (h x hxOutside) hx
  simp at hFar

theorem FrontierWithin.fresh_subset {c : Cut G} {region : Finset V} {r : ℕ}
    (h : c.FrontierWithin region (r + 1)) {x : V} (hx : 0 < (c.profile x).1) :
    c.freshNeighbors x ⊆ region := by
  intro y hy
  by_contra hOutside
  have hAdj := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
  have hFar := root_far (h y hOutside) hx
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hAdj.symm] at hFar
  omega

theorem FrontierWithin.eraseRoot {c : Cut G} {region : Finset V} {r : ℕ}
    (h : c.FrontierWithin region (r + 1)) {x : V} (hx : 0 < (c.profile x).1)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) :
    (c.eraseRoot x J hJ keep).FrontierWithin region r := by
  intro w hw
  exact eraseRoot_far (h w hw) hx J hJ keep

end PEPSProofs.FrontierFive.Cut

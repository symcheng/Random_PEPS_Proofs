import PEPSProofs.CheckerboardStarRelaxation
import PEPSProofs.CheckerboardStarStop

/-! The two-step trim is a relaxation, and it preserves all stop-price
inputs through the next deletion. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem trimForStar_relaxation (c : Cut G) : c.Relaxation c.trimForStar := by
  classical
  exact ⟨Finset.filter_subset _ _, rfl⟩

end PEPSProofs.FrontierFive.Cut

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem cutWeightPrices_eq_of_profiles (c d : Cut G) (black : V → Bool)
    (hSel : c.selected = d.selected) (hProfile : ∀ e ∈ c.selected, c.profile e.1 = d.profile e.1) :
    cutWeightPrices c black = cutWeightPrices d black := by
  unfold cutWeightPrices
  rw [← hSel]
  apply Multiset.map_congr rfl
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  rw [hProfile e he]

theorem cutWeightPrices_trimForStar (c : Cut G) (black : V → Bool) :
    cutWeightPrices c.trimForStar black = cutWeightPrices c black :=
  cutWeightPrices_eq_of_profiles _ _ black rfl fun e he ↦ c.profile_trimForStar he e.1 (Or.inl rfl)

theorem generalStopUpper_trimForStar (c : Cut G) (black : V → Bool) :
    generalStopUpper c.trimForStar black = generalStopUpper c black := by
  have hs : c.trimForStar.selected = c.selected := rfl
  simp only [generalStopUpper, Cut.blackSelected, hs, cutWeightPrices_trimForStar]

/-- In matched children, the exact sorted endpoint charges agree even
when one branch first discards the old deletions outside the trim. -/
theorem generalStopUpper_eraseRoot_trimForStar (c : Cut G) (black : V → Bool) {x y : V}
    (hxy : (x, y) ∈ c.selected) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x)
    (hJ' : J ⊆ c.trimForStar.freshNeighbors x) (keep : Bool) :
    generalStopUpper (c.trimForStar.eraseRoot x J hJ' keep) black =
      generalStopUpper (c.eraseRoot x J hJ keep) black := by
  let d := c.trimForStar.eraseRoot x J hJ' keep
  let e := c.eraseRoot x J hJ keep
  have hs : d.selected = e.selected := rfl
  have hp (f : V × V) (hf : f ∈ d.selected) : d.profile f.1 = e.profile f.1 :=
    c.profile_eraseRoot_trimForStar hxy J hJ hJ' keep (hs ▸ hf)
  have hw := cutWeightPrices_eq_of_profiles d e black hs hp
  change generalStopUpper d black = generalStopUpper e black
  simp only [generalStopUpper, Cut.blackSelected, hs, hw]

end PEPSProofs.ReadoutBorn.CheckerboardStar

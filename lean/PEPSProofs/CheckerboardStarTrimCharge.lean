import PEPSProofs.CheckerboardStarPlanarCheckedRow

/-! Compare the deletion charge before and after a two-step trim at the
same site. The comparison transports the values assigned to each child. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Trimming preserves the legal subsets of a selected root. -/
def trimStarInputs (c : Cut G) {x y : V} (hxy : (x, y) ∈ c.selected) :
    Inputs c.trimForStar x ≃ Inputs c x where
  toFun K := ⟨K.val, by simpa only [c.freshNeighbors_trimForStar hxy] using K.prop⟩
  invFun K := ⟨K.val, by simpa only [c.freshNeighbors_trimForStar hxy] using K.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- All tariffs and divisors of a root deletion agree with those on the
trimmed cut. Matching inputs carry identical supplied values. -/
theorem discountedDeletionCharge_trimForStar (c : Cut G) (black : V → Bool)
    {x y : V} (hxy : (x, y) ∈ c.selected) (kind : PlanarDeletionKind)
    (v u : Inputs c x → ℝ) :
    discountedDeletionCharge c.trimForStar black x kind
      (v ∘ trimStarInputs c hxy) (u ∘ trimStarInputs c hxy) =
      discountedDeletionCharge c black x kind v u := by
  let e := trimStarInputs c hxy
  have hSum (f : Inputs c x → ℝ) :
      (∑ J, f (e J) / (inputDivisor c.trimForStar x J : ℝ)) =
        ∑ J, f J / (inputDivisor c x J : ℝ) := by
    apply Fintype.sum_equiv e
    intro J
    simp only [inputDivisor, c.freshNeighbors_trimForStar hxy]
    rfl
  have hSpectators : spectators c.trimForStar x = spectators c x := rfl
  have hHaar : (∏ z ∈ spectators c.trimForStar x, (endpointHaar c.trimForStar black z : ℝ)) =
      ∏ z ∈ spectators c x, (endpointHaar c black z : ℝ) := by
    rw [hSpectators]
    apply Finset.prod_congr rfl
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
    rw [endpointHaar, endpointHaar, c.profile_trimForStar hf f.1 (Or.inl rfl)]
  have hEmpty : e ⟨∅, Finset.empty_mem_powerset _⟩ = ⟨∅, Finset.empty_mem_powerset _⟩ :=
    Subtype.ext rfl
  unfold discountedDeletionCharge
  simp only [c.profile_trimForStar hxy x (Or.inl rfl), hHaar, Function.comp_apply]
  cases kind
  · rw [hEmpty]
  · rw [hSum]
  · rw [hSum, hSum]

end PEPSProofs.ReadoutBorn.CheckerboardStar

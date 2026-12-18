import PEPSProofs.CheckerboardStarStop
import PEPSProofs.CheckerboardStarTorusProfiles

/-! The executable form of the planar trim used by a witness checker. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem mem_starPlanarNeighbors_iff (x y : ℤ × ℤ) :
    y ∈ starPlanarNeighbors x ↔ coordinateAdjacent x y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [starPlanarNeighbors, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [starSpoke, Prod.ext_iff, coordinateAdjacent] at hi ⊢ <;> omega
  · rintro (⟨h₂, h₁ | h₁⟩ | ⟨h₁, h₂ | h₂⟩)
    · refine ⟨0, Prod.ext ?_ ?_⟩ <;> simp [starSpoke] <;> omega
    · refine ⟨2, Prod.ext ?_ ?_⟩ <;> simp [starSpoke] <;> omega
    · refine ⟨1, Prod.ext ?_ ?_⟩ <;> simp [starSpoke] <;> omega
    · refine ⟨3, Prod.ext ?_ ?_⟩ <;> simp [starSpoke] <;> omega

/-- The intermediate site in a two-edge path can be enumerated from four
ordinary neighbors. The search is exact on the integer coordinate chart. -/
def starPlanarNearSearch (x y : ℤ × ℤ) : Prop :=
  x = y ∨ y ∈ starPlanarNeighbors x ∨ ∃ z ∈ starPlanarNeighbors x, y ∈ starPlanarNeighbors z

instance (x y : ℤ × ℤ) : Decidable (starPlanarNearSearch x y) := by
  unfold starPlanarNearSearch
  infer_instance

theorem starPlanarNearSearch_iff (x y : ℤ × ℤ) : starPlanarNearSearch x y ↔ starPlanarNear x y := by
  simp only [starPlanarNearSearch, starPlanarNear, mem_starPlanarNeighbors_iff]

def starPlanarTrimSearch (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Finset (ℤ × ℤ) :=
  R.filter fun y ↦ ∃ e ∈ E, starPlanarNearSearch e.1 y

theorem starPlanarTrimSearch_eq (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    starPlanarTrimSearch R E = starPlanarTrim R E := by
  ext y
  simp only [starPlanarTrimSearch, starPlanarTrim, Finset.mem_filter, starPlanarNearSearch_iff]

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- The exact rational endpoint weights in the planar representation. -/
def starPlanarWeightPrices (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) : Multiset ℚ :=
  (E.image Prod.fst).val.map fun y ↦ weight (black y) (starPlanarProfile R E y).1 (starPlanarProfile R E y).2

/-- Transport the whole multiset, so the rounding of a product can use
identical ascending input prices in both representations. -/
theorem starTorus_weightPrices_transport {L r : ℕ} [NeZero L] [Fact (1 < L)]
    [DecidableRel (torusGraph L L).Adj] (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p) :
    cutWeightPrices c torusBlack = starPlanarWeightPrices R E planarBlack := by
  let f := starTorusChart root turns
  have hEndpoints : c.selected.image Prod.fst = (E.image Prod.fst).image f := by
    rw [hSelected, Finset.image_image, Finset.image_image]
    rfl
  have hBox (p : ℤ × ℤ) (hp : p ∈ E.image Prod.fst) : inOffsetBox r p := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact (hE e he).1
  have hInj : Set.InjOn f (E.image Prod.fst) := fun x hx y hy hEq ↦
    starTorusChart_injOn (by omega) root turns (hBox x hx) (hBox y hy) hEq
  rw [cutWeightPrices, hEndpoints, Finset.image_val_of_injOn hInj, Multiset.map_map, starPlanarWeightPrices]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  change weight (torusBlack (f p)) (c.profile (f p)).1 (c.profile (f p)).2 = _
  rw [hBlack p hp, starTorus_profile_transport (r := r) hL root turns p (hBox p hp) c R E hRemoved hSelected hR hE]

end PEPSProofs.ReadoutBorn.CheckerboardStar

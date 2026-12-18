import PEPSProofs.FrontierInduction
import PEPSProofs.UniformFrontierEnvelope
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Count the old and new selected legs in a frontier deletion. -/

namespace PEPSProofs

open scoped BigOperators

namespace FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of selected legs at endpoints other than the deleted root. -/
def spectatorLegCount (c : Cut G) (x : V) : ℕ :=
  (c.selected.filter fun e ↦ e.1 ≠ x).card

theorem selected_card_eq_spectator_add_root (c : Cut G) (x : V) :
    c.selected.card = c.spectatorLegCount x + (c.profile x).1 := by
  have hroot : (c.selectedAt x).card = (c.selected.filter fun e ↦ e.1 = x).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h
  rw [spectatorLegCount, show (c.profile x).1 = (c.selectedAt x).card from rfl, hroot, add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := c.selected) (fun e ↦ e.1 = x)).symm

theorem child_selected_card (c : Cut G) (x : V) (hx : x ∉ c.removed) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) :
    (c.child x J keep).selected.card = (if keep then c.spectatorLegCount x else 0) + J.card := by
  rw [c.child_eq_eraseRoot x J hJ]
  have himage : (J.image (fun v ↦ (v, x))).card = J.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)
  cases keep
  · simpa [eraseRoot] using himage
  · have hd : Disjoint (c.selected.filter fun e ↦ e.1 ≠ x) (J.image fun v ↦ (v, x)) := by
      refine Finset.disjoint_left.mpr fun e he hnew ↦ hx ?_
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hnew
      exact (c.valid (v, x) (Finset.mem_filter.mp he).1).2.2
    simp only [eraseRoot, ite_true, Finset.card_union_of_disjoint hd, himage,
      spectatorLegCount]

theorem spectatorLegCount_eq_sum (c : Cut G) (x : V) :
    c.spectatorLegCount x = ∑ v ∈ c.spectatorSites x, (c.profile v).1 := by
  have hf : (c.selected.filter fun e ↦ e.1 ≠ x : Set (V × V)).MapsTo Prod.fst (c.spectatorSites x) := by
    intro e he
    obtain ⟨hselected, hne⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Finset.card_pos.mpr ⟨e.2, mem_selectedAt.mpr (by cases e; exact hselected)⟩⟩
  unfold spectatorLegCount
  rw [Finset.card_eq_sum_card_fiberwise hf]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
  have hfiber : (c.selected.filter (fun e ↦ e.1 ≠ x)).filter (fun e ↦ e.1 = v) =
      c.selected.filter (fun e ↦ e.1 = v) := by
    ext e
    simp only [Finset.mem_filter]
    grind
  rw [hfiber]
  symm
  apply Finset.card_image_of_injOn
  intro e he f hf h
  exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h

end FrontierFive.Cut

namespace UniformFrontier

open FrontierFive (Cut rootTypes)

theorem Reference.spectatorHaar_product_le (b : Reference) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : Cut G) (x : V) (hroot : c.profile x ∈ rootTypes)
    (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1) :
    (∏ v ∈ c.spectatorSites x, haar b.bond b.physical (c.profile v).1 0) ≤
      b.spectatorBound (c.profile x).1 (c.spectatorLegCount x) := by
  let parts := (c.spectatorSites x).toList.map fun v ↦ (c.profile v).1
  have hparts : ∀ s ∈ parts, 0 < s ∧ s ≤ (c.profile x).1 := by
    intro s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2, hmax v⟩
  have h := b.spectatorProduct_le_bound (c.profile x) hroot parts hparts
  simpa only [parts, List.map_map, Function.comp_apply, Finset.prod_map_toList,
    Finset.sum_map_toList, ← c.spectatorLegCount_eq_sum x] using h

theorem Reference.inputWeight_eq_sum_powerset (b : Reference) {V : Type*} [DecidableEq V]
    (freshSites : Finset V) (r : ℕ) :
    (∑ J ∈ freshSites.powerset,
      (1 / (b.bond : ℚ)) ^ (freshSites.card - J.card) * b.weight (r + J.card)) =
      b.inputWeight freshSites.card r := by
  rw [Finset.sum_powerset, Reference.inputWeight]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_powersetCard j freshSites
    (fun k ↦ (1 / (b.bond : ℚ)) ^ (freshSites.card - k) * b.weight (r + k)),
    nsmul_eq_mul, mul_assoc]

end UniformFrontier

end PEPSProofs

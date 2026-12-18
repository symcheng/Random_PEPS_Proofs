import PEPSProofs.CheckerboardStarStop

/-! The scalar charge at a black deletion prices each old spectator on
the actual cut, using its own selected and separately traced legs. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

private theorem selectedWeight_pos_table : ∀ (black : Bool) (o t : Fin 4),
    o.val + 1 + t.val ≤ 4 → 0 < weight black (o.val + 1) t.val := by
  decide +kernel

private theorem whiteHaar_le_weight_table : ∀ (o t : Fin 4), o.val + 1 + t.val ≤ 4 →
    haar false (o.val + 1) t.val ≤ weight false (o.val + 1) t.val := by
  decide +kernel

private theorem blackHaar_le_ratio_mul_weight_table : ∀ t : Fin 4,
    haar true 1 t.val ≤ blackSpectatorRatio * weight true 1 t.val := by
  decide +kernel

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem selectedProfile_index (c : Cut G) {y : V}
    (hy : y ∈ c.selected.image Prod.fst) (hDegree : G.degree y ≤ 4) :
    ∃ o t : Fin 4, (c.profile y).1 = o.val + 1 ∧ (c.profile y).2 = t.val ∧
      o.val + 1 + t.val ≤ 4 := by
  obtain ⟨⟨u, z⟩, hz, rfl⟩ := Finset.mem_image.mp hy
  change G.degree u ≤ 4 at hDegree
  have hSelected : 0 < (c.profile u).1 := Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hz⟩
  have hSum := c.profile_fresh_sum u
  exact ⟨⟨(c.profile u).1 - 1, by omega⟩, ⟨(c.profile u).2, by omega⟩,
    by dsimp; omega, rfl, by dsimp; omega⟩

/-- Each selected black endpoint supplies one selected leg under the star invariant. -/
theorem blackSelected_profile_fst (c : Cut G) (black : V → Bool)
    (hStar : c.BlackStar black) {y : V} (hy : y ∈ c.selected.image Prod.fst)
    (hBlack : black y = true) : (c.profile y).1 = 1 := by
  obtain ⟨⟨u, z⟩, hz, rfl⟩ := Finset.mem_image.mp hy
  simp [Cut.profile, c.blackStar_selectedAt_singleton black hStar
    (Cut.mem_blackSelected.mpr ⟨hz, hBlack⟩)]

theorem blackSelectedRootWeight_pos (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hDegree : G.degree x ≤ 4) : 0 < weight true 1 (c.profile x).2 := by
  obtain ⟨o, t, ho, ht, hTotal⟩ := selectedProfile_index c hx hDegree
  rw [blackSelected_profile_fst c black hStar hx hBlack] at ho
  rw [ho, ht]
  exact selectedWeight_pos_table true o t hTotal

theorem cutWeightPrices_prod_pos_of_degree_le_four (c : Cut G) (black : V → Bool)
    (hDegree : ∀ y, G.degree y ≤ 4) : 0 < (cutWeightPrices c black).prod := by
  change 0 < ∏ y ∈ c.selected.image Prod.fst, weight (black y) (c.profile y).1 (c.profile y).2
  refine Finset.prod_pos fun y hy ↦ ?_
  obtain ⟨o, t, ho, ht, hTotal⟩ := selectedProfile_index c hy (hDegree y)
  rw [ho, ht]
  exact selectedWeight_pos_table (black y) o t hTotal

/-- White spectator Haar factors cost at most their endpoint weights. Under
the star invariant exactly `b - 1` spectators are black, each costing at
most `blackSpectatorRatio` times its endpoint weight. -/
theorem blackSpectatorProduct_mul_weight_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hDegree : ∀ y, G.degree y ≤ 4) :
    (∏ y ∈ spectators c x, endpointHaar c black y) * weight true 1 (c.profile x).2 ≤
      blackSpectatorRatio ^ ((c.blackSelected black).card - 1) * (cutWeightPrices c black).prod := by
  let w (y : V) := weight (black y) (c.profile y).1 (c.profile y).2
  let ratio (y : V) := if black y = true then blackSpectatorRatio else 1
  have hLocal (y : V) (hy : y ∈ spectators c x) : endpointHaar c black y ≤ ratio y * w y := by
    have hEndpoint := (Finset.mem_erase.mp hy).2
    obtain ⟨o, t, ho, ht, hTotal⟩ := selectedProfile_index c hEndpoint (hDegree y)
    cases h : black y with
    | false =>
        simpa only [endpointHaar, ratio, w, h, ho, ht, Bool.false_eq_true, ite_false, one_mul]
          using whiteHaar_le_weight_table o t hTotal
    | true =>
        have hOne := blackSelected_profile_fst c black hStar hEndpoint h
        simpa only [endpointHaar, ratio, w, h, hOne, ht, ite_true] using
          blackHaar_le_ratio_mul_weight_table t
  have hCount : ((spectators c x).filter fun y ↦ black y = true).card =
      (c.blackSelected black).card - 1 := by
    rw [spectators, Finset.filter_erase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hBlack⟩),
      blackSelected_card_eq_endpoints c black hStar]
  have hRatio : (∏ y ∈ spectators c x, ratio y) =
      blackSpectatorRatio ^ ((c.blackSelected black).card - 1) := by
    dsimp only [ratio]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hCount]
  have hRoot : w x = weight true 1 (c.profile x).2 := by
    simp only [w, hBlack, blackSelected_profile_fst c black hStar hx hBlack]
  calc
    _ ≤ (∏ y ∈ spectators c x, ratio y * w y) * weight true 1 (c.profile x).2 :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun y _ ↦ endpointHaar_nonneg c black y) hLocal)
        (blackSelectedRootWeight_pos c black x hStar hx hBlack (hDegree x)).le
    _ = blackSpectatorRatio ^ ((c.blackSelected black).card - 1) * (cutWeightPrices c black).prod := by
      rw [Finset.prod_mul_distrib, hRatio, mul_assoc, ← hRoot]
      congr 1
      exact Finset.prod_erase_mul _ w hx

theorem blackSpectatorProduct_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hDegree : ∀ y, G.degree y ≤ 4) :
    (∏ y ∈ spectators c x, endpointHaar c black y) ≤
      blackSpectatorRatio ^ ((c.blackSelected black).card - 1) / weight true 1 (c.profile x).2 *
        (cutWeightPrices c black).prod := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (blackSelectedRootWeight_pos c black x hStar hx hBlack (hDegree x))]
  exact blackSpectatorProduct_mul_weight_le c black x hStar hx hBlack hDegree

/-- The old-spectator multiplier after division by the parent weight. -/
theorem blackSpectatorProduct_div_cutWeightPrices_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hDegree : ∀ y, G.degree y ≤ 4) :
    (∏ y ∈ spectators c x, endpointHaar c black y) / (cutWeightPrices c black).prod ≤
      blackSpectatorRatio ^ ((c.blackSelected black).card - 1) / weight true 1 (c.profile x).2 := by
  rw [div_le_iff₀ (cutWeightPrices_prod_pos_of_degree_le_four c black hDegree)]
  exact blackSpectatorProduct_le c black x hStar hx hBlack hDegree

end PEPSProofs.ReadoutBorn.CheckerboardStar

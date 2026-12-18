import PEPSProofs.CheckerboardStarStop

/-! The matrix-child sum at a black deletion keeps the old spectators and
takes the product of the two possible prices at each fresh white leg. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

private theorem whiteGrowth_prices (o t : Fin 4) (h : o.val + t.val ≤ 3) :
    weight false (o.val + 1) t.val + weight false o.val (t.val + 1) / 6 ≤
      whiteGrowth * weight false o.val t.val := by
  fin_cases o <;> fin_cases t <;> first | decide +kernel | contradiction

private theorem weight_nonneg (black : Bool) (o t : ℕ) : 0 ≤ weight black o t := by
  unfold weight
  split <;> positivity

private theorem mixedFactor_nonneg (b : ℕ) : 0 ≤ mixedFactor b := by
  unfold mixedFactor
  positivity

private theorem sum_fresh_products {V : Type*} [DecidableEq V]
    (fresh : Finset V) (kept traced : V → ℚ) :
    (∑ J ∈ fresh.powerset,
      (∏ y ∈ fresh, if y ∈ J then kept y else traced y) /
        (6 : ℚ) ^ (fresh.card - J.card)) =
      ∏ y ∈ fresh, (kept y + traced y / 6) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hSub := Finset.mem_powerset.mp hJ
  have hKeep : fresh.filter (· ∈ J) = J := by
    ext y
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hy ↦ hSub hy)
  have hTrace : fresh.filter (· ∉ J) = fresh \ J := by
    ext y
    exact Finset.mem_filter.trans Finset.mem_sdiff.symm
  rw [Finset.prod_ite, hKeep, hTrace, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_sdiff_of_subset hSub, mul_div_assoc]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private def endpointWeight (c : Cut G) (black : V → Bool) (y : V) : ℚ :=
  weight (black y) (c.profile y).1 (c.profile y).2

private theorem endpointWeight_nonneg (c : Cut G) (black : V → Bool) (y : V) :
    0 ≤ endpointWeight c black y :=
  weight_nonneg _ _ _

private theorem endpointWeight_of_removed (c : Cut G) (black : V → Bool)
    (y : V) (hy : y ∈ c.removed) : endpointWeight c black y = 1 := by
  simp [endpointWeight, Cut.profile, c.selectedAt_eq_empty_of_removed y hy, weight]

private theorem cutWeightPrices_prod_eq_univ (c : Cut G) (black : V → Bool) :
    (cutWeightPrices c black).prod = ∏ y, endpointWeight c black y := by
  change (∏ y ∈ c.selected.image Prod.fst, endpointWeight c black y) = _
  refine Finset.prod_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
  have hEmpty : c.selectedAt y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    hy (Finset.mem_image.mpr ⟨(y, z), Cut.mem_selectedAt.mp hz, rfl⟩)
  simp [endpointWeight, Cut.profile, hEmpty, weight]

private theorem black_matrix_count (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    ((c.eraseRoot x J hJ true).blackSelected black).card = (c.blackSelected black).card - 1 := by
  obtain ⟨⟨u, z⟩, hz, rfl⟩ := Finset.mem_image.mp hx
  have hRoot : (u, z) ∈ c.blackSelected black := Cut.mem_blackSelected.mpr ⟨hz, hBlack⟩
  have hCut : (c.eraseRoot u J hJ true).blackSelected black =
      (c.blackSelected black).erase (u, z) := by
    ext ⟨y, w⟩
    rw [Cut.mem_blackSelected, Finset.mem_erase, Cut.mem_blackSelected]
    constructor
    · rintro ⟨hm, hb⟩
      change (y, w) ∈ (c.selected.filter fun a ↦ a.1 ≠ u) ∪ J.image (fun v ↦ (v, u)) at hm
      rcases Finset.mem_union.mp hm with hOld | hNew
      · obtain ⟨hOld, hne⟩ := Finset.mem_filter.mp hOld
        exact ⟨fun h ↦ hne (congrArg Prod.fst h), hOld, hb⟩
      · obtain ⟨v, hv, h⟩ := Finset.mem_image.mp hNew
        have hAdj := (G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp (hJ hv)).1
        exact (hColor hAdj (hBlack.trans ((congrArg (black ∘ Prod.fst) h).trans hb).symm)).elim
    · rintro ⟨hne, hOld, hb⟩
      refine ⟨?_, hb⟩
      change (y, w) ∈ (c.selected.filter fun a ↦ a.1 ≠ u) ∪ J.image (fun v ↦ (v, u))
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hOld, ?_⟩)
      intro hy
      exact hne (Prod.ext hy (hStar.2 (y, w) (Cut.mem_blackSelected.mpr ⟨hOld, hb⟩) (u, z) hRoot))
  rw [hCut, Finset.card_erase_of_mem hRoot]

/-- The manuscript's matrix price bound for a black root, applied to all
matrix children of the original cut. The input error is at the remaining
depth. Its general stop bound includes the erased-root history. -/
theorem blackMatrixChildSum_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ y, G.degree y ≤ 4)
    (error : Cut G → ℚ)
    (hStop : ∀ d, error d ≤ generalStopPrice d black) :
    (∑ J : Inputs c x,
      error (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) /
        (inputDivisor c x J : ℚ)) ≤
      whiteGrowth ^ (c.freshNeighbors x).card * mixedFactor ((c.blackSelected black).card - 1) /
        weight true 1 (c.profile x).2 * (cutWeightPrices c black).prod := by
  let fresh := c.freshNeighbors x
  let outsideRoot := (Finset.univ : Finset V).erase x
  let remote := ∏ y ∈ outsideRoot \ fresh, endpointWeight c black y
  let kept (y : V) := weight false ((c.profile y).1 + 1) (c.profile y).2
  let traced (y : V) := weight false (c.profile y).1 ((c.profile y).2 + 1)
  let factor := mixedFactor ((c.blackSelected black).card - 1)
  have hFactor : 0 ≤ factor := mixedFactor_nonneg _
  have hRemote : 0 ≤ remote := Finset.prod_nonneg fun y _ ↦ endpointWeight_nonneg c black y
  obtain ⟨⟨u, z⟩, hz, hu⟩ := Finset.mem_image.mp hx
  change u = x at hu
  subst u
  have hLive : x ∉ c.removed := (c.valid (x, z) hz).2.1
  have hRootProfile : (c.profile x).1 = 1 := by
    simp [Cut.profile, c.blackStar_selectedAt_singleton black hStar
      (Cut.mem_blackSelected.mpr ⟨hz, hBlack⟩)]
  have hRootTraced : (c.profile x).2 < 4 := by
    have h := c.profile_fresh_sum x
    have hd := hDegree x
    omega
  have hRootWeight : 0 < weight true 1 (c.profile x).2 := by
    have h : ∀ t : Fin 4, 0 < weight true 1 t.val := by decide +kernel
    exact h ⟨(c.profile x).2, hRootTraced⟩
  have hFreshAdj {y : V} (hy : y ∈ fresh) : G.Adj x y :=
    (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
  have hFreshWhite {y : V} (hy : y ∈ fresh) : black y = false := by
    have hne := hColor (hFreshAdj hy)
    rw [hBlack] at hne
    cases h : black y <;> simp_all
  have hFreshOutside : fresh ⊆ outsideRoot := fun y hy ↦
    Finset.mem_erase.mpr ⟨(hFreshAdj hy).ne', Finset.mem_univ y⟩
  have hParent : (cutWeightPrices c black).prod =
      weight true 1 (c.profile x).2 * (remote * ∏ y ∈ fresh, endpointWeight c black y) := by
    rw [cutWeightPrices_prod_eq_univ, ← Finset.insert_erase (Finset.mem_univ x)]
    rw [Finset.prod_insert (Finset.notMem_erase _ _), ← Finset.prod_sdiff hFreshOutside]
    simp only [endpointWeight, hBlack, hRootProfile, remote, outsideRoot]
  have hChild (J : Inputs c x) :
      (cutWeightPrices (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black).prod =
        remote * ∏ y ∈ fresh, if y ∈ J.val then kept y else traced y := by
    let hJ := Finset.mem_powerset.mp J.property
    let d := c.eraseRoot x J.val hJ true
    change (cutWeightPrices d black).prod = _
    rw [cutWeightPrices_prod_eq_univ, ← Finset.insert_erase (Finset.mem_univ x),
      Finset.prod_insert (Finset.notMem_erase _ _), ← Finset.prod_sdiff hFreshOutside,
      endpointWeight_of_removed d black x (Finset.mem_insert_self _ _), one_mul]
    congr 1
    · refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
      by_cases hRemoved : y ∈ c.removed
      · rw [endpointWeight_of_removed d black y (Finset.mem_insert_of_mem hRemoved),
          endpointWeight_of_removed c black y hRemoved]
      · have hAdj : ¬G.Adj y x := fun h ↦ (Finset.mem_sdiff.mp hy).2
          (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr h.symm, hRemoved⟩)
        simp only [endpointWeight, d, c.profile_eraseRoot_keep_of_not_adj x y hne hAdj J.val hJ]
    · refine Finset.prod_congr rfl fun y hy ↦ ?_
      simp only [endpointWeight, d, c.profile_eraseRoot_matrix_in_fresh x J.val hJ hLive hy,
        hFreshWhite hy]
      split <;> rfl
  have hBranch (J : Inputs c x) :
      error (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) ≤
        (factor * remote) * ∏ y ∈ fresh, if y ∈ J.val then kept y else traced y := by
    let hJ := Finset.mem_powerset.mp J.property
    let d := c.eraseRoot x J.val hJ true
    change error d ≤ _
    refine (hStop d).trans ?_
    unfold generalStopPrice
    split
    · exact mul_nonneg (mul_nonneg hFactor hRemote)
        (Finset.prod_nonneg fun y _ ↦ by
          split <;> exact weight_nonneg _ _ _)
    · rw [black_matrix_count c black x hStar hx hBlack hColor J.val hJ,
        show (cutWeightPrices d black).prod = _ from hChild J, ← mul_assoc]
  have hProfile {y : V} (hy : y ∈ fresh) : (c.profile y).1 + (c.profile y).2 ≤ 3 := by
    have hxy : x ∈ c.freshNeighbors y := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset y x).mpr (hFreshAdj hy).symm, hLive⟩
    have hCard := Finset.card_pos.mpr ⟨x, hxy⟩
    have h := c.profile_fresh_sum y
    have hd := hDegree y
    omega
  have hLocal :
      (∏ y ∈ fresh, (kept y + traced y / 6)) ≤
        whiteGrowth ^ fresh.card * ∏ y ∈ fresh, endpointWeight c black y := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun y _ ↦ add_nonneg (weight_nonneg _ _ _)
      (div_nonneg (weight_nonneg _ _ _) (by norm_num))) fun y hy ↦ ?_
    have hp := hProfile hy
    simp only [kept, traced, endpointWeight, hFreshWhite hy]
    exact whiteGrowth_prices ⟨(c.profile y).1, by omega⟩ ⟨(c.profile y).2, by omega⟩ hp
  calc
    _ ≤ ∑ J : Inputs c x, (factor * remote) *
        ((∏ y ∈ fresh, if y ∈ J.val then kept y else traced y) /
          (6 : ℚ) ^ (fresh.card - J.val.card)) := by
      refine Finset.sum_le_sum fun J _ ↦ ?_
      rw [← mul_div_assoc]
      simpa only [inputDivisor, Nat.cast_pow, Nat.cast_ofNat, fresh] using
        div_le_div_of_nonneg_right (hBranch J)
          (pow_nonneg (by norm_num : (0 : ℚ) ≤ 6) (fresh.card - J.val.card))
    _ = (factor * remote) * ∏ y ∈ fresh, (kept y + traced y / 6) := by
      have hSum := Finset.sum_attach fresh.powerset fun J : Finset V ↦
        (∏ y ∈ fresh, if y ∈ J then kept y else traced y) / (6 : ℚ) ^ (fresh.card - J.card)
      rw [← Finset.mul_sum, Finset.univ_eq_attach, hSum, sum_fresh_products]
    _ ≤ (factor * remote) * (whiteGrowth ^ fresh.card *
          ∏ y ∈ fresh, endpointWeight c black y) :=
      mul_le_mul_of_nonneg_left hLocal (mul_nonneg hFactor hRemote)
    _ = _ := by
      rw [hParent]
      change _ = whiteGrowth ^ fresh.card * factor / weight true 1 (c.profile x).2 * _
      field_simp [hRootWeight.ne']

/-- Real matrix-child errors inherit the exact rational upper bound
once each actual child satisfies its smaller-depth stop estimate. -/
theorem realBlackMatrixChildSum_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ y, G.degree y ≤ 4)
    (error : Inputs c x → ℝ)
    (hStop : ∀ J : Inputs c x, error J ≤
      (generalStopPrice (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black : ℝ)) :
    (∑ J, error J / (inputDivisor c x J : ℝ)) ≤
      ((whiteGrowth ^ (c.freshNeighbors x).card * mixedFactor ((c.blackSelected black).card - 1) /
        weight true 1 (c.profile x).2 * (cutWeightPrices c black).prod : ℚ) : ℝ) := by
  have hRat := blackMatrixChildSum_le c black x hStar hx hBlack hColor hDegree
    (fun d ↦ generalStopPrice d black) (fun _ ↦ le_rfl)
  calc
    _ ≤ ∑ J : Inputs c x,
        (generalStopPrice (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black : ℝ) /
          (inputDivisor c x J : ℝ) :=
      Finset.sum_le_sum fun J _ ↦ div_le_div_of_nonneg_right (hStop J) (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast hRat

end PEPSProofs.ReadoutBorn.CheckerboardStar

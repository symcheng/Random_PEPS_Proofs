import PEPSProofs.CheckerboardStarLocality
import PEPSProofs.CheckerboardStarStep
import Mathlib.Data.Multiset.Sort

/-! The general stopping value uses the exact sorted, rounded frontier
product, with the empty selection assigned zero. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)

/-- Evaluate a product of integer cells in the checker order. The multiset
can be assembled from local prices and a shared remote multiset. -/
def sortedProductUpper (init : ℕ) (entries : Multiset ℕ) : ℕ :=
  entries.sort.foldl mulUpper init

private def weightOrder (a b : ℕ) : Decidable (a ≤ b) :=
  decidable_of_iff (a - b = 0) Nat.sub_eq_zero_iff_le

private def insertSortedWeights (xs : List ℕ) : List ℕ :=
  @List.insertionSort ℕ (· ≤ ·) weightOrder xs

private theorem insertSortedWeights_perm (xs : List ℕ) : (insertSortedWeights xs).Perm xs :=
  @List.perm_insertionSort ℕ (· ≤ ·) weightOrder xs

private theorem insertSortedWeights_pairwise (xs : List ℕ) : (insertSortedWeights xs).Pairwise (· ≤ ·) :=
  @List.pairwise_insertionSort ℕ (· ≤ ·) weightOrder inferInstance inferInstance xs

private def insertionSortedWeights (entries : Multiset ℕ) : List ℕ :=
  Quot.liftOn entries insertSortedWeights fun _ _ h ↦
    ((insertSortedWeights_perm _).trans (h.trans (insertSortedWeights_perm _).symm)).eq_of_pairwise'
      (insertSortedWeights_pairwise _) (insertSortedWeights_pairwise _)

private theorem insertionSortedWeights_eq_sort (entries : Multiset ℕ) :
    insertionSortedWeights entries = entries.sort := by
  induction entries using Quotient.inductionOn with
  | h xs =>
    have hPerm : (insertSortedWeights xs).Perm ((↑xs : Multiset ℕ).sort) := by
      rw [Multiset.coe_sort]
      exact (insertSortedWeights_perm _).trans (List.mergeSort_perm _ _).symm
    exact hPerm.eq_of_pairwise' (insertSortedWeights_pairwise _) (Multiset.pairwise_sort _ _)

/-- The same sorted fold, evaluated by structural recursion for short witness rows. -/
def insertionSortedProductUpper (init : ℕ) (entries : Multiset ℕ) : ℕ :=
  (insertionSortedWeights entries).foldl mulUpper init

@[simp] theorem insertionSortedProductUpper_eq (init : ℕ) (entries : Multiset ℕ) :
    insertionSortedProductUpper init entries = sortedProductUpper init entries := by
  rw [insertionSortedProductUpper, insertionSortedWeights_eq_sort, sortedProductUpper]

/-- A checked sorted representative can be used directly in the fold. -/
theorem sortedProductUpper_of_sorted (init : ℕ) (entries : Multiset ℕ) (weights : List ℕ)
    (hEntries : (weights : Multiset ℕ) = entries) (hSorted : weights.Pairwise (· ≤ ·)) :
    sortedProductUpper init entries = weights.foldl mulUpper init := by
  have hPerm : entries.sort.Perm weights := Multiset.coe_eq_coe.mp
    ((Multiset.sort_eq entries (· ≤ ·)).trans hEntries.symm)
  have hSort : entries.sort = weights := hPerm.eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hSorted
  rw [sortedProductUpper, hSort]

theorem realGrid_sortedProduct_le (init : ℕ) (entries : Multiset ℚ)
    (hNonneg : ∀ x ∈ entries, 0 ≤ x) :
    realGrid init * (entries.map fun x : ℚ ↦ (x : ℝ)).prod ≤
      realGrid (sortedProductUpper init (entries.map roundUp)) := by
  induction entries using Quotient.inductionOn with
  | h xs =>
    change realGrid init * (xs.map fun x : ℚ ↦ (x : ℝ)).prod ≤
      realGrid (((xs.map roundUp).mergeSort).foldl mulUpper init)
    have hCast := List.prod_map_le_prod_map₀ (fun x : ℚ ↦ (x : ℝ)) (realGrid ∘ roundUp)
      (fun x hx ↦ by exact_mod_cast hNonneg x hx) (fun x _ ↦ realGrid_roundUp_ge x)
    have hPerm := ((List.mergeSort_perm (xs.map roundUp) (fun x y ↦ x ≤ y)).map realGrid).prod_eq.symm
    have hProduct : (xs.map fun x : ℚ ↦ (x : ℝ)).prod ≤ ((xs.map roundUp).map realGrid).prod := by
      simpa only [List.map_map] using hCast
    rw [hPerm] at hProduct
    exact (mul_le_mul_of_nonneg_left hProduct (realGrid_nonneg init)).trans
      (realGrid_foldl_product_le (xs.map roundUp).mergeSort init)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def cutWeightPrices (c : Cut G) (black : V → Bool) : Multiset ℚ :=
  (c.selected.image Prod.fst).val.map fun y ↦ weight (black y) (c.profile y).1 (c.profile y).2

theorem cutWeightPrices_nonneg (c : Cut G) (black : V → Bool) (x : ℚ)
    (h : x ∈ cutWeightPrices c black) : 0 ≤ x := by
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
  unfold weight
  split <;> positivity

omit [Fintype V] [DecidableRel G.Adj] in
/-- Under the common-parent invariant each black endpoint supplies exactly
one selected edge, so the two black counts used in the proof agree. -/
theorem blackSelected_card_eq_endpoints (c : Cut G) (black : V → Bool) (h : c.BlackStar black) :
    ((c.selected.image Prod.fst).filter fun y ↦ black y = true).card = (c.blackSelected black).card := by
  have hImage : (c.blackSelected black).image Prod.fst =
      (c.selected.image Prod.fst).filter fun y ↦ black y = true := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Cut.mem_blackSelected]
    constructor
    · rintro ⟨e,⟨he,hBlack⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,hBlack⟩
    · rintro ⟨⟨e,he,rfl⟩,hBlack⟩
      exact ⟨e,⟨he,hBlack⟩,rfl⟩
  rw [← hImage]
  exact Finset.card_image_of_injOn fun e he f hf hFirst ↦ Prod.ext hFirst (h.2 e he f hf)

private theorem matrix_endpoints (c : Cut G) (x : V) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    (c.eraseRoot x J hJ true).selected.image Prod.fst = (c.selected.image Prod.fst).erase x ∪ J := by
  ext y
  simp only [Cut.eraseRoot, ite_true, Finset.image_union, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro (⟨e,⟨he,hne⟩,rfl⟩ | ⟨e,⟨z,hz,rfl⟩,rfl⟩)
    · exact Or.inl ⟨hne,e,he,rfl⟩
    · exact Or.inr hz
  · rintro (⟨hne,e,he,rfl⟩ | hy)
    · exact Or.inl ⟨e,⟨he,hne⟩,rfl⟩
    · exact Or.inr ⟨(y,x),⟨y,hy,rfl⟩,rfl⟩

/-- Every matrix child has the same multiset of remote weights. Only
the weights in the deleted root's immediate neighborhood need recomputing. -/
theorem cutWeightPrices_matrix_eq (c : Cut G) (black : V → Bool) (x : V)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    let d := c.eraseRoot x J hJ true
    let prior := (c.selected.image Prod.fst).erase x
    cutWeightPrices d black =
      ((prior.filter fun y ↦ G.Adj y x) ∪ J).val.map
        (fun y ↦ weight (black y) (d.profile y).1 (d.profile y).2) +
      (prior.filter fun y ↦ ¬G.Adj y x).val.map
        (fun y ↦ weight (black y) (c.profile y).1 (c.profile y).2) := by
  intro d prior
  have hx : x ∉ prior ∪ J := by
    rw [Finset.mem_union, not_or]
    exact ⟨by simp [prior], fun h ↦ ((G.mem_neighborFinset x x).mp (Finset.mem_sdiff.mp (hJ h)).1).ne rfl⟩
  have hLocal (y : V) (hy : y ∈ J) : G.Adj y x :=
    ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp (hJ hy)).1).symm
  have hNear : (prior ∪ J).filter (fun y ↦ G.Adj y x) = (prior.filter fun y ↦ G.Adj y x) ∪ J := by
    ext y
    by_cases hy : y ∈ J <;> simp [hy, hLocal]
  have hFar : (prior ∪ J).filter (fun y ↦ ¬G.Adj y x) = prior.filter fun y ↦ ¬G.Adj y x := by
    ext y
    by_cases hy : y ∈ J <;> simp [hy, hLocal]
  have hSplit := c.matrix_prices_split x (prior ∪ J) hx J hJ
    (fun y p ↦ weight (black y) p.1 p.2)
  simpa only [cutWeightPrices, d, matrix_endpoints c x J hJ, hNear, hFar, prior] using hSplit

/-- The general stop price is K_b times the selected endpoint product.
An empty selection has zero squared error. -/
def generalStopPrice (c : Cut G) (black : V → Bool) : ℚ :=
  if c.selected = ∅ then 0 else mixedFactor (c.blackSelected black).card * (cutWeightPrices c black).prod

/-- Exact integer evaluator matching the verifier's general stop case on
cuts with at most three black spokes. -/
def generalStopUpper (c : Cut G) (black : V → Bool) : ℕ :=
  if c.selected = ∅ then 0 else
    sortedProductUpper (roundUp (mixedFactor (c.blackSelected black).card)) ((cutWeightPrices c black).map roundUp)

theorem generalStopPrice_le_realGrid (c : Cut G) (black : V → Bool) :
    (generalStopPrice c black : ℝ) ≤ realGrid (generalStopUpper c black) := by
  unfold generalStopPrice generalStopUpper
  split
  · simp [realGrid]
  · let entries := cutWeightPrices c black
    have hProd : (↑entries.prod : ℝ) = (entries.map fun x : ℚ ↦ (x : ℝ)).prod := by
      exact map_multiset_prod (Rat.castHom ℝ) entries
    rw [Rat.cast_mul, hProd]
    refine (mul_le_mul_of_nonneg_right (realGrid_roundUp_ge _) ?_).trans
      (realGrid_sortedProduct_le _ _ (cutWeightPrices_nonneg c black))
    apply Multiset.prod_nonneg
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact_mod_cast cutWeightPrices_nonneg c black x hx

end PEPSProofs.ReadoutBorn.CheckerboardStar

import PEPSProofs.BornSparsePacking
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Collect the marked-site costs in a connecting support and its exterior
ring. The constant accounts for the two holes and the first measured site. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem sparseSupport_reweight_powers
    {C x θ γ r : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (hγ : 1 ≤ γ) (hr : 0 < r) (a b m : ℕ)
    (hm : (m : ℝ) ≤ 1 + 2 * ((a : ℝ) + b + 2) / r) :
    C * (x ^ a * θ ^ b) * γ ^ m ≤
      (C * γ ^ (1 + 4 / r)) * ((γ ^ (2 / r) * x) ^ a * (γ ^ (2 / r) * θ) ^ b) := by
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hpower :
      γ ^ m ≤ γ ^ (1 + 4 / r) * (γ ^ (2 / r)) ^ a * (γ ^ (2 / r)) ^ b := by
    rw [← Real.rpow_natCast γ m, ← Real.rpow_mul_natCast hγ₀.le,
      ← Real.rpow_mul_natCast hγ₀.le, ← Real.rpow_add hγ₀, ← Real.rpow_add hγ₀]
    apply Real.rpow_le_rpow_of_exponent_le hγ
    refine hm.trans_eq ?_
    field_simp [hr.ne']
    ring
  calc
    _ ≤ C * (x ^ a * θ ^ b) *
        (γ ^ (1 + 4 / r) * (γ ^ (2 / r)) ^ a * (γ ^ (2 / r)) ^ b) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by simp only [mul_pow]; ac_rfl

private theorem product_with_marked_sites {V : Type*} [DecidableEq V] (S K : Finset V) (x γ : ℝ) :
    (∏ v ∈ S, x * (if v ∈ K then γ else 1)) = x ^ S.card * γ ^ (S ∩ K).card := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter,
    Finset.filter_mem_eq_inter, Finset.prod_const]

/-- A bound for each interior and ring weight, with a possible factor
`γ` at each measured site, gives the inflated percolation weights. -/
theorem bornSparseSupport_weighted_product_le {V : Type*} [DecidableEq V]
    (S B K : Finset V) (wS wB : V → ℝ) {C x θ γ r : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hγ : 1 ≤ γ) (hr : 0 < r)
    (hS : ∀ v ∈ S, 0 ≤ wS v ∧ wS v ≤ x * (if v ∈ K then γ else 1))
    (hB : ∀ v ∈ B, 0 ≤ wB v ∧ wB v ≤ θ * (if v ∈ K then γ else 1))
    (hcount : (((S ∩ K).card + (B ∩ K).card : ℕ) : ℝ) ≤
      1 + 2 * ((S.card : ℝ) + B.card + 2) / r) :
    C * ((∏ v ∈ S, wS v) * ∏ v ∈ B, wB v) ≤
      (C * γ ^ (1 + 4 / r)) *
        ((γ ^ (2 / r) * x) ^ S.card * (γ ^ (2 / r) * θ) ^ B.card) := by
  have hProdS : (∏ v ∈ S, wS v) ≤ x ^ S.card * γ ^ (S ∩ K).card := by
    rw [← product_with_marked_sites S K]
    exact Finset.prod_le_prod₀ (fun v hv ↦ (hS v hv).1) (fun v hv ↦ (hS v hv).2)
  have hProdB : (∏ v ∈ B, wB v) ≤ θ ^ B.card * γ ^ (B ∩ K).card := by
    rw [← product_with_marked_sites B K]
    exact Finset.prod_le_prod₀ (fun v hv ↦ (hB v hv).1) (fun v hv ↦ (hB v hv).2)
  have hB₀ : 0 ≤ ∏ v ∈ B, wB v := Finset.prod_nonneg fun v hv ↦ (hB v hv).1
  have hγ₀ : 0 ≤ γ := zero_le_one.trans hγ
  calc
    _ ≤ C * ((x ^ S.card * γ ^ (S ∩ K).card) * (θ ^ B.card * γ ^ (B ∩ K).card)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hProdS hProdB hB₀ (by positivity)) hC
    _ = C * (x ^ S.card * θ ^ B.card) * γ ^ ((S ∩ K).card + (B ∩ K).card) := by
      rw [pow_add]
      ac_rfl
    _ ≤ _ := sparseSupport_reweight_powers hC hx hθ hγ hr _ _ _ hcount

/-- Exchanging the two holes preserves the counts in the corresponding
deletion schedules. The retained target contains one hole and the skipped
root is the other hole. -/
theorem bornSparseSupport_deletion_counts {V : Type*} [DecidableEq V]
    (S B U K : Finset V) (v w : V) (hvw : v ≠ w)
    (hS : S ⊆ U) (hSB : Disjoint S B) (hK : K ⊆ U)
    (hvU : v ∉ U) (hwU : w ∉ U) (hvB : v ∉ B) (hwB : w ∉ B) :
    let W := insert v (insert w (S ∪ B))
    (((W ∩ insert v U) \ K).card = 1 + (S \ K).card + ((B ∩ U) \ K).card) ∧
      ((W ∩ K).card = (S ∩ K).card + (B ∩ K).card) ∧
      (((W \ insert v U).erase w).card = (B \ U).card) := by
  intro W
  have hvK : v ∉ K := fun h ↦ hvU (hK h)
  have hwK : w ∉ K := fun h ↦ hwU (hK h)
  have hvS : v ∉ S := fun h ↦ hvU (hS h)
  have hwS : w ∉ S := fun h ↦ hwU (hS h)
  have hOrd : (W ∩ insert v U) \ K = insert v ((S \ K) ∪ ((B ∩ U) \ K)) := by
    ext i
    by_cases hiv : i = v
    · subst i
      simp [W, hvK]
    by_cases hiw : i = w
    · subst i
      simp [W, hvw.symm, hwU, hwS, hwB]
    simp only [W, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
      hiv, hiw, false_or]
    have hiU : i ∈ S → i ∈ U := fun h ↦ hS h
    tauto
  have hMarked : W ∩ K = (S ∩ K) ∪ (B ∩ K) := by
    ext i
    by_cases hiv : i = v
    · subst i
      simp [W, hvK]
    by_cases hiw : i = w
    · subst i
      simp [W, hwK]
    simp only [W, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, hiv, hiw, false_or,
      or_and_right]
  have hSkip : (W \ insert v U).erase w = B \ U := by
    ext i
    by_cases hiv : i = v
    · subst i
      simp [W, hvB]
    by_cases hiw : i = w
    · subst i
      simp [W, hwB]
    simp only [W, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
      hiv, hiw, false_or]
    have hiU : i ∈ S → i ∈ U := fun h ↦ hS h
    tauto
  have hOrdDisjoint : Disjoint (S \ K) ((B ∩ U) \ K) :=
    hSB.mono Finset.sdiff_subset (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have hMarkedDisjoint : Disjoint (S ∩ K) (B ∩ K) :=
    hSB.mono Finset.inter_subset_left Finset.inter_subset_left
  have hv' : v ∉ (S \ K) ∪ ((B ∩ U) \ K) := by simp [hvS, hvB]
  rw [hOrd, hMarked, hSkip, Finset.card_insert_of_notMem hv',
    Finset.card_union_of_disjoint hOrdDisjoint, Finset.card_union_of_disjoint hMarkedDisjoint]
  omega

/-- Apply separated-site packing to the full deletion region, then charge
only the interior and the ring. Both holes are unmeasured. -/
theorem bornSparseSupport_packed_product_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S B K : Finset V) (v w : V) (hvw : v ≠ w)
    (hSB : Disjoint S B) (hvS : v ∉ S) (hwS : w ∉ S) (hvB : v ∉ B) (hwB : w ∉ B)
    (hvK : v ∉ K) (hwK : w ∉ K)
    (hConnected : (G.induce (↑(insert v (insert w (S ∪ B))) : Set V)).Connected)
    {r : ℕ} (hr : 0 < r) (hsep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → r ≤ G.dist i j)
    (wS wB : V → ℝ) {C x θ γ : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hγ : 1 ≤ γ)
    (hS : ∀ i ∈ S, 0 ≤ wS i ∧ wS i ≤ x * (if i ∈ K then γ else 1))
    (hB : ∀ i ∈ B, 0 ≤ wB i ∧ wB i ≤ θ * (if i ∈ K then γ else 1)) :
    C * ((∏ i ∈ S, wS i) * ∏ i ∈ B, wB i) ≤
      (C * γ ^ (1 + 4 / (r : ℝ))) *
        ((γ ^ (2 / (r : ℝ)) * x) ^ S.card * (γ ^ (2 / (r : ℝ)) * θ) ^ B.card) := by
  let W := insert v (insert w (S ∪ B))
  have hw : w ∉ S ∪ B := by simp [hwS, hwB]
  have hv : v ∉ insert w (S ∪ B) := by simp [hvw, hvS, hvB]
  have hcard : W.card = S.card + B.card + 2 := by
    simp [W, Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hw,
      Finset.card_union_of_disjoint hSB, Nat.add_assoc]
  have hMarked : (W ∩ K).card = (S ∩ K).card + (B ∩ K).card :=
    (bornSparseSupport_deletion_counts S B (S ∪ K) K v w hvw
      Finset.subset_union_left hSB Finset.subset_union_right
      (by simp [hvS, hvK]) (by simp [hwS, hwK]) hvB hwB).2.1
  have hCount := sparseSeparated_card_inter_le G W K hConnected hr hsep
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  apply bornSparseSupport_weighted_product_le S B K wS wB hC hx hθ hγ hrReal hS hB
  simpa only [hMarked, hcard, Nat.cast_add, Nat.cast_ofNat] using hCount

end PEPSProofs.ReadoutBorn

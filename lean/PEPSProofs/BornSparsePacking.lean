import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! In a connected support, separated measurement sites occupy disjoint
short path prefixes. This proves the packing bound of `ext:lem:steiner`. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private theorem separated_card_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (X : Finset V) {r : ℕ} (hr : 0 < r)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ G.dist x y) (hn : 1 < X.card) :
    r * X.card ≤ 2 * Fintype.card V := by
  let q := (r - 1) / 2
  let B (x : V) := Finset.univ.filter fun y ↦ G.dist x y ≤ q
  have hq : 2 * q < r := by dsimp only [q]; omega
  have hcover (x : V) (hx : x ∈ X) : q + 1 ≤ (B x).card := by
    have hex : (X.erase x).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hx]
      omega)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨w, hw, hwlen⟩ := hG.exists_path_of_dist x y
    have hrw : r ≤ w.length := hwlen ▸ hsep x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
    have hpos (i : ℕ) (hi : i ∈ Finset.range (q + 1)) : i ≤ q := by
      have := Finset.mem_range.mp hi
      omega
    have hlength (i : ℕ) (hi : i ∈ Finset.range (q + 1)) : i ≤ w.length := by
      have := hpos i hi
      omega
    have hInject : Set.InjOn w.getVert (Finset.range (q + 1) : Set ℕ) := by
      intro i hi j hj hij
      exact hw.getVert_injOn (hlength i hi) (hlength j hj) hij
    have hsubset : (Finset.range (q + 1)).image w.getVert ⊆ B x := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (G.dist_le (w.take i)).trans (by rw [w.take_length]; exact (min_le_left _ _).trans (hpos i hi))
    simpa only [Finset.card_image_of_injOn hInject, Finset.card_range] using Finset.card_le_card hsubset
  have hdisj : (X : Set V).PairwiseDisjoint B := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hxz := (Finset.mem_filter.mp hz).2
    have hyz := (Finset.mem_filter.mp hz').2
    have htri := hG.dist_triangle (u := x) (v := z) (w := y)
    rw [G.dist_comm (u := z) (v := y)] at htri
    have hfar := hsep x hx y hy hne
    omega
  have hsum : X.card * (q + 1) ≤ Fintype.card V := by
    calc
      _ = ∑ x ∈ X, (q + 1) := by simp
      _ ≤ ∑ x ∈ X, (B x).card := Finset.sum_le_sum fun x hx ↦ hcover x hx
      _ = (X.biUnion B).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  calc
    r * X.card ≤ 2 * (q + 1) * X.card := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (X.card * (q + 1)) := by ac_rfl
    _ ≤ 2 * Fintype.card V := Nat.mul_le_mul_left _ hsum

/-- An `r`-separated measurement set has at most `1 + 2 |S| / r`
vertices in any connected support `S`. Distances in the hypothesis are in
the original graph, including paths that leave the support. -/
theorem sparseSeparated_card_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S X : Finset V) (hS : (G.induce (S : Set V)).Connected)
    {r : ℕ} (hr : 0 < r) (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ G.dist x y) :
    ((S ∩ X).card : ℝ) ≤ 1 + 2 * (S.card : ℝ) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases hsmall : (S ∩ X).card ≤ 1
  · have hcast : ((S ∩ X).card : ℝ) ≤ 1 := by exact_mod_cast hsmall
    exact hcast.trans (le_add_of_nonneg_right (by positivity))
  · let Y := (S ∩ X).subtype (· ∈ S)
    have hcard : Y.card = (S ∩ X).card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem fun z hz ↦ (Finset.mem_inter.mp hz).1
    let J : SimpleGraph S := G.induce (S : Set V)
    have hsep' (x : S) (hx : x ∈ Y) (y : S) (hy : y ∈ Y) (hne : x ≠ y) : r ≤ J.dist x y := by
      obtain ⟨w, hlen⟩ := hS.exists_walk_length_eq_dist x y
      have hmap := G.dist_le (w.map (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom)
      rw [SimpleGraph.Walk.length_map, hlen] at hmap
      exact (hsep x (Finset.mem_inter.mp (Finset.mem_subtype.mp hx)).2 y
        (Finset.mem_inter.mp (Finset.mem_subtype.mp hy)).2 (fun h ↦ hne (Subtype.ext h))).trans hmap
    have hmul := separated_card_mul_le J hS Y hr hsep' (by rw [hcard]; omega)
    rw [hcard, Fintype.card_coe] at hmul
    have hreal : ((S ∩ X).card : ℝ) * r ≤ 2 * (S.card : ℝ) := by
      rw [mul_comm ((S ∩ X).card : ℝ)]
      exact_mod_cast hmul
    exact ((le_div_iff₀ hr').2 hreal).trans (le_add_of_nonneg_left zero_le_one)

end PEPSProofs.ReadoutBorn

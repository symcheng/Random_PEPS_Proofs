import PEPSProofs.ReadoutComponentFibers
import PEPSProofs.ReadoutContourCountWideDilation
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Site-percolation summation of connected two-hole supports. The root
is held occupied, so the total weight over its possible components is at most one. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def bernoulliWeight (x : ℝ) (A E : Finset V) : ℝ :=
  x ^ E.card * (1 - x) ^ (A \ E).card

omit [Fintype V] in
private theorem sum_bernoulliWeight (x : ℝ) (A : Finset V) :
    ∑ E ∈ A.powerset, bernoulliWeight x A E = 1 := by
  simpa only [bernoulliWeight, Finset.prod_const, add_sub_cancel, one_pow] using
    (Finset.prod_add (fun _ : V ↦ x) (fun _ : V ↦ 1 - x) A).symm

private theorem mem_neighborhoodRing_iff (S : Finset V) (u : V) :
    u ∈ neighborhoodRing G S ↔ u ∉ S ∧ ∃ z ∈ S, G.Adj z u := by
  simp only [neighborhoodRing, Finset.mem_biUnion, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  tauto

private theorem component_fiber_bernoulliWeight (x : ℝ) {S E : Finset V} {v : V}
    (hv : v ∈ S) (hE : E ⊆ componentExterior G S) :
    bernoulliWeight x (Finset.univ.erase v) (S.erase v ∪ E) =
      (x ^ (S.card - 1) * (1 - x) ^ (neighborhoodRing G S).card) *
        bernoulliWeight x (componentExterior G S) E := by
  have hInside : Disjoint (S.erase v) E := Finset.disjoint_left.mpr fun z hz hzE ↦
    ((mem_componentExterior G S z).mp (hE hzE)).1 (Finset.mem_of_mem_erase hz)
  have hOutside : Disjoint (neighborhoodRing G S) (componentExterior G S \ E) := by
    apply Finset.disjoint_left.mpr
    intro z hz hze
    obtain ⟨_, y, hy, hadj⟩ := (mem_neighborhoodRing_iff S z).mp hz
    exact ((mem_componentExterior G S z).mp (Finset.mem_sdiff.mp hze).1).2 y hy hadj
  have hDiff : Finset.univ.erase v \ (S.erase v ∪ E) =
      neighborhoodRing G S ∪ (componentExterior G S \ E) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      mem_neighborhoodRing_iff, mem_componentExterior]
    by_cases hz : z = v
    · subst z
      simp [hv]
    · by_cases hzS : z ∈ S
      · simp [hz, hzS]
      · by_cases hAdj : ∃ y ∈ S, G.Adj y z
        · have hnoE : z ∉ E := by
            obtain ⟨y, hy, hadj⟩ := hAdj
            exact fun hzE ↦ ((mem_componentExterior G S z).mp (hE hzE)).2 y hy hadj
          simp [hz, hzS, hAdj, hnoE]
        · have hAway : ∀ y ∈ S, ¬G.Adj y z := fun y hy ha ↦ hAdj ⟨y, hy, ha⟩
          simpa [hz, hzS, hAdj] using (fun _ : z ∉ E ↦ hAway)
  rw [bernoulliWeight, bernoulliWeight, hDiff, Finset.card_union_of_disjoint hInside,
    Finset.card_union_of_disjoint hOutside, Finset.card_erase_of_mem hv, pow_add, pow_add]
  ac_rfl

/-- Summed weights of all root components surviving an interior restriction,
with the root already open and the neighboring exterior vertices closed. -/
theorem rootComponents_percolation_sum_le_one (B : Finset V) (v : V) {x : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    (∑ S ∈ exteriorRootComponents G B v,
      x ^ (S.card - 1) * (1 - x) ^ (neighborhoodRing G S).card) ≤ 1 := by
  classical
  let A := (Finset.univ : Finset V).erase v
  let E := A.powerset.filter fun T ↦ ¬replicaRootComponent G T v ⊆ B
  have hFiber := congrArg Complex.re
    (sum_by_exteriorRootComponent G B v (fun T ↦ (bernoulliWeight x A T : ℂ)))
  simp only [Complex.re_sum, Complex.ofReal_re] at hFiber
  change (∑ T ∈ E, bernoulliWeight x A T) = _ at hFiber
  have hInner (S : Finset V) (hS : S ∈ exteriorRootComponents G B v) :
      (∑ W ∈ (componentExterior G S).powerset, bernoulliWeight x A (S.erase v ∪ W)) =
        x ^ (S.card - 1) * (1 - x) ^ (neighborhoodRing G S).card := by
    have hv := ((mem_exteriorRootComponents G B v S).mp hS).1
    simp only [A]
    calc
      _ = ∑ W ∈ (componentExterior G S).powerset,
          (x ^ (S.card - 1) * (1 - x) ^ (neighborhoodRing G S).card) *
            bernoulliWeight x (componentExterior G S) W :=
        Finset.sum_congr rfl fun W hW ↦ component_fiber_bernoulliWeight x hv (Finset.mem_powerset.mp hW)
      _ = _ := by rw [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  calc
    _ = ∑ T ∈ E, bernoulliWeight x A T := by
      rw [hFiber]
      exact (Finset.sum_congr rfl hInner).symm
    _ ≤ ∑ T ∈ A.powerset, bernoulliWeight x A T :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ ↦
        mul_nonneg (pow_nonneg hx _) (pow_nonneg (sub_nonneg.mpr hx₁) _)
    _ = 1 := sum_bernoulliWeight x A

omit [DecidableRel G.Adj] in
private theorem dist_add_one_le_card_of_rootComponent {S B : Finset V} {v w : V}
    (hS : S ∈ exteriorRootComponents G B v) (hw : w ∈ S) : G.dist v w + 1 ≤ S.card := by
  obtain ⟨hv, hconn, _⟩ := (mem_exteriorRootComponents G B v S).mp hS
  have hwRoot : w ∈ replicaRootComponent G (S.erase v) v := by rwa [hconn]
  obtain ⟨hw', hwalk⟩ := (mem_replicaRootComponent G (S.erase v) v w).mp hwRoot
  obtain ⟨p, hp, _⟩ := hwalk.exists_path_of_dist
  have hle := G.dist_le (p.map (SimpleGraph.Embedding.induce (G := G)
    (↑(insert v (S.erase v)) : Set V)).toHom)
  have hlen := hp.length_lt
  rw [SimpleGraph.Walk.length_map] at hle
  change G.dist v w ≤ p.length at hle
  change p.length < Fintype.card ↥(insert v (S.erase v)) at hlen
  rw [Fintype.card_coe] at hlen
  have hcard := congrArg Finset.card (Finset.insert_erase hv)
  omega

/-- Summation in `fd:thm:main` and `ext:prop:tilted`, from a per-support
weight with `S.card - 2` active sites and `neighborhoodRing` boundary sites. -/
theorem twoHoleSupport_geometric_sum {A : Finset (Finset V)} {B : Finset V} {v w : V}
    (hvw : v ≠ w) (hA : A ⊆ exteriorRootComponents G B v) (hw : ∀ S ∈ A, w ∈ S)
    {x x' θ : ℝ} (hx : 0 < x) (hxx' : x < x') (hθ : 0 ≤ θ) (hxθ : x' ≤ 1 - θ) :
    (∑ S ∈ A, x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card) ≤
      x⁻¹ * (x / x') ^ G.dist v w := by
  have hx' : 0 < x' := hx.trans hxx'
  have hx'₁ : x' ≤ 1 := hxθ.trans (sub_le_self _ hθ)
  have hθ' : θ ≤ 1 - x' := by linarith
  have hnonneg : 0 ≤ x / x' := div_nonneg hx.le hx'.le
  have hratio : x / x' ≤ 1 := (div_le_one hx').mpr hxx'.le
  have hpoint (S : Finset V) (hS : S ∈ A) :
      x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card ≤
        (x⁻¹ * (x / x') ^ G.dist v w) *
          (x' ^ (S.card - 1) * (1 - x') ^ (neighborhoodRing G S).card) := by
    let k := S.card - 1
    have hv := ((mem_exteriorRootComponents G B v S).mp (hA hS)).1
    have htwo : 2 ≤ S.card := (Finset.one_lt_card_iff.mpr ⟨v, w, hv, hw S hS, hvw⟩)
    have hdist : G.dist v w ≤ k := by
      have := dist_add_one_le_card_of_rootComponent (hA hS) (hw S hS)
      dsimp only [k]
      omega
    have hpower : x ^ (S.card - 2) = x⁻¹ * ((x / x') ^ k * x' ^ k) := by
      have hk : k = S.card - 2 + 1 := by dsimp only [k]; omega
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx'.ne'), hk, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ hx.ne', one_mul]
    calc
      _ ≤ x ^ (S.card - 2) * (1 - x') ^ (neighborhoodRing G S).card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ hθ' _) (pow_nonneg hx.le _)
      _ = (x⁻¹ * (x / x') ^ k) * (x' ^ k * (1 - x') ^ (neighborhoodRing G S).card) := by
        rw [hpower]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hnonneg hratio hdist) (inv_nonneg.mpr hx.le))
        (mul_nonneg (pow_nonneg hx'.le _) (pow_nonneg (sub_nonneg.mpr hx'₁) _))
  have hmass : (∑ S ∈ A, x' ^ (S.card - 1) * (1 - x') ^ (neighborhoodRing G S).card) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun S _ _ ↦
      mul_nonneg (pow_nonneg hx'.le _) (pow_nonneg (sub_nonneg.mpr hx'₁) _)).trans
      (rootComponents_percolation_sum_le_one B v hx'.le hx'₁)
  exact (Finset.sum_le_sum hpoint).trans (by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hx.le) (pow_nonneg hnonneg _)) hmass)

end PEPSProofs.ReadoutBorn

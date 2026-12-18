module

public import PEPSProofs.FrontierFive
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Rat.BigOperators

/-!
# Propagation of projected frontier errors at bond dimension five

Each selected cut leg is represented by its remaining endpoint followed by its
deleted endpoint. A simple graph therefore distinguishes the fresh input legs
by their remaining endpoint, as on a square torus of side at least three.
-/

@[expose] public section

namespace PEPSProofs.FrontierFive

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The geometric data indexing a projected frontier comparison. -/
structure Cut (G : SimpleGraph V) where
  removed : Finset V
  selected : Finset (V × V)
  valid : ∀ e ∈ selected, G.Adj e.1 e.2 ∧ e.1 ∉ removed ∧ e.2 ∈ removed

namespace Cut

def selectedAt (c : Cut G) (v : V) : Finset V :=
  (c.selected.filter fun e ↦ e.1 = v).image Prod.snd

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_selectedAt {c : Cut G} {v y : V} :
    y ∈ c.selectedAt v ↔ (v, y) ∈ c.selected := by
  rw [selectedAt, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, z⟩, h, rfl⟩
    have hm := Finset.mem_filter.mp h
    exact hm.2 ▸ hm.1
  · intro h
    exact ⟨(v, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

def cutNeighbors (c : Cut G) (v : V) : Finset V :=
  G.neighborFinset v ∩ c.removed

def freshNeighbors (c : Cut G) (v : V) : Finset V :=
  G.neighborFinset v \ c.removed

theorem selectedAt_subset_cutNeighbors (c : Cut G) (v : V) :
    c.selectedAt v ⊆ c.cutNeighbors v := by
  intro y hy
  have hv := c.valid (v, y) (mem_selectedAt.mp hy)
  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y).mpr hv.1, hv.2.2⟩

/-- The selected and separately traced legs of a remaining site. -/
def profile (c : Cut G) (v : V) : Profile :=
  ((c.selectedAt v).card, (c.cutNeighbors v \ c.selectedAt v).card)

theorem profile_sum (c : Cut G) (v : V) :
    (c.profile v).1 + (c.profile v).2 = (c.cutNeighbors v).card := by
  rw [profile, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (c.selectedAt_subset_cutNeighbors v)

theorem profile_fresh_sum (c : Cut G) (v : V) :
    (c.profile v).1 + (c.profile v).2 + (c.freshNeighbors v).card = G.degree v := by
  rw [c.profile_sum, cutNeighbors, freshNeighbors, add_comm, SimpleGraph.degree]
  exact Finset.card_sdiff_add_card_inter (G.neighborFinset v) c.removed

theorem fresh_profile_eq_card (c : Cut G) (v : V) (hdegree : G.degree v = 4) :
    fresh (c.profile v) = (c.freshNeighbors v).card := by
  have h := c.profile_fresh_sum v
  rw [hdegree] at h
  unfold fresh
  omega

/-- Select a root with the largest number of selected legs. Any deterministic
choice among maxima gives the same estimates. -/
theorem exists_maximal_root (c : Cut G) (h : c.selected.Nonempty) :
    ∃ x : V, 0 < (c.profile x).1 ∧ ∀ v, (c.profile v).1 ≤ (c.profile x).1 := by
  obtain ⟨⟨v, y⟩, hv⟩ := h
  have hpositive : 0 < (c.profile v).1 :=
    Finset.card_pos.mpr ⟨y, mem_selectedAt.mpr hv⟩
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ (c.profile u).1)
    ⟨v, Finset.mem_univ _⟩
  exact ⟨x, hpositive.trans_le (hmax v (Finset.mem_univ _)), fun u ↦ hmax u (Finset.mem_univ _)⟩

theorem rootType_mem (c : Cut G) (x : V) (hdegree : G.degree x = 4)
    (hselected : 0 < (c.profile x).1) : c.profile x ∈ rootTypes := by
  have hsum := c.profile_fresh_sum x
  rw [hdegree] at hsum
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩,
    hselected, ?_⟩ <;> omega

theorem neighborType_mem (c : Cut G) (x y : V) (hy : y ∈ c.freshNeighbors x)
    (hx : x ∉ c.removed) (hdegree : G.degree y = 4)
    (hmax : (c.profile y).1 ≤ (c.profile x).1) : c.profile y ∈ neighborTypes (c.profile x) := by
  have hxy := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
  have hback : x ∈ c.freshNeighbors y :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hx⟩
  have hpos : 0 < (c.freshNeighbors y).card := Finset.card_pos.mpr ⟨x, hback⟩
  have hsum := c.profile_fresh_sum y
  rw [hdegree] at hsum
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by omega⟩

/-- Delete `x` and select just the new inputs in `J`, optionally keeping all
old spectators. The two choices give the matrix and the scalar comparisons. -/
def eraseRoot (c : Cut G) (x : V) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x)
    (keepSpectators : Bool) : Cut G where
  removed := insert x c.removed
  selected := (if keepSpectators then c.selected.filter fun e ↦ e.1 ≠ x else ∅) ∪
    J.image (fun v ↦ (v, x))
  valid := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · cases keepSpectators
      · simp at he
      · have hm := Finset.mem_filter.mp he
        have hv := c.valid e hm.1
        exact ⟨hv.1, by simp [hm.2, hv.2.1], Finset.mem_insert_of_mem hv.2.2⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      have hy := Finset.mem_sdiff.mp (hJ hv)
      have hxy := (G.mem_neighborFinset x v).mp hy.1
      exact ⟨hxy.symm, by simp [hxy.ne', hy.2], Finset.mem_insert_self x c.removed⟩

/-- Every selected endpoint is at least `t` graph edges from the changed site. -/
def Far (c : Cut G) (w : V) (t : ℕ) : Prop :=
  ∀ e ∈ c.selected, t ≤ G.dist w e.1

theorem root_far {c : Cut G} {w x : V} {t : ℕ}
    (h : c.Far w t) (hx : 0 < (c.profile x).1) : t ≤ G.dist w x := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hx
  exact h (x, y) (mem_selectedAt.mp hy)

theorem root_not_removed (c : Cut G) (x : V) (hx : 0 < (c.profile x).1) : x ∉ c.removed := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hx
  exact (c.valid (x, y) (mem_selectedAt.mp hy)).2.1

theorem eraseRoot_far {c : Cut G} {w x : V} {t : ℕ}
    (h : c.Far w (t + 1)) (hx : 0 < (c.profile x).1)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) :
    (c.eraseRoot x J hJ keep).Far w t := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · cases keep
    · simp at he
    · exact Nat.le_of_succ_le (h e (Finset.mem_filter.mp he).1)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    have hyx := ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp (hJ hy)).1).symm
    have hdist := hyx.reachable.dist_triangle_right w
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyx] at hdist
    have hroot := root_far h hx
    change t ≤ G.dist w y
    omega

theorem selectedAt_eraseRoot (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) (v : V) :
    (c.eraseRoot x J hJ keep).selectedAt v =
      (if keep = true ∧ v ≠ x then c.selectedAt v else ∅) ∪
        (if v ∈ J then {x} else ∅) := by
  ext y
  cases keep <;> by_cases hv : v = x <;> by_cases hy : v ∈ J <;>
    simp_all [mem_selectedAt, eraseRoot, eq_comm (a := x) (b := y), or_comm]

theorem cutNeighbors_eraseRoot (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) (v : V) :
    (c.eraseRoot x J hJ keep).cutNeighbors v =
      if G.Adj v x then insert x (c.cutNeighbors v) else c.cutNeighbors v := by
  ext y
  simp only [cutNeighbors, Finset.mem_inter, eraseRoot, Finset.mem_insert]
  split <;> simp_all [Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset] <;> grind

theorem profile_eraseRoot_matrix_in_fresh (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (hx : x ∉ c.removed)
    {v : V} (hv : v ∈ c.freshNeighbors x) :
    (c.eraseRoot x J hJ true).profile v =
      if v ∈ J then ((c.profile v).1 + 1, (c.profile v).2)
      else ((c.profile v).1, (c.profile v).2 + 1) := by
  have hAdj := ((G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hv).1).symm
  have hnot : x ∉ c.cutNeighbors v := fun h ↦ hx (Finset.mem_inter.mp h).2
  have hnotSel : x ∉ c.selectedAt v := fun h ↦ hnot (c.selectedAt_subset_cutNeighbors v h)
  rw [profile, selectedAt_eraseRoot, cutNeighbors_eraseRoot, ite_eq_left hAdj]
  by_cases h : v ∈ J
  · simp [h, hAdj.ne, profile, Finset.card_insert_of_notMem hnotSel,
      Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hnot]
  · simp [h, hAdj.ne, profile, Finset.insert_sdiff_of_notMem _ hnotSel,
      Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_sdiff.mp h).1)]

/-- Tracing the old spectators converts all of their old selected legs to traced
legs in the scalar branch. -/
theorem profile_eraseRoot_scalar_selected (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (hx : x ∉ c.removed)
    {v : V} (hv : v ∈ J) :
    (c.eraseRoot x J hJ false).profile v = (1, (c.profile v).1 + (c.profile v).2) := by
  have hAdj := ((G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp (hJ hv)).1).symm
  have hnot : x ∉ c.cutNeighbors v := fun h ↦ hx (Finset.mem_inter.mp h).2
  have hset : insert x (c.cutNeighbors v) \ {x} = c.cutNeighbors v := by
    ext y
    by_cases h : y = x <;> simp [h, hnot]
  rw [profile, selectedAt_eraseRoot, cutNeighbors_eraseRoot, ite_eq_left hAdj, c.profile_sum]
  simp [hv, hset]

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedAt_eq_empty_of_removed (c : Cut G) (v : V) (h : v ∈ c.removed) :
    c.selectedAt v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact (c.valid (v, u) (mem_selectedAt.mp hu)).2.1 h

def siteWeight (c : Cut G) (v : V) : ℚ :=
  weight (c.profile v).1 (c.profile v).2

def frontierWeight (c : Cut G) : ℚ :=
  ∏ v, c.siteWeight v

def spectatorWeight (c : Cut G) (x : V) : ℚ :=
  ∏ v ∈ Finset.univ.erase x, c.siteWeight v

private theorem weight_zero_selected (t : ℕ) : weight 0 t = 1 := by
  rfl

private theorem siteWeight_removed (c : Cut G) (v : V) (h : v ∈ c.removed) :
    c.siteWeight v = 1 := by
  simp [siteWeight, profile, c.selectedAt_eq_empty_of_removed v h, weight_zero_selected]

theorem siteWeight_eraseRoot_matrix_off_fresh (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) {v : V} (hv : v ∉ c.freshNeighbors x)
    (hneq : v ≠ x) : (c.eraseRoot x J hJ true).siteWeight v = c.siteWeight v := by
  by_cases hOld : v ∈ c.removed
  · rw [siteWeight_removed c v hOld,
      siteWeight_removed (c.eraseRoot x J hJ true) v (Finset.mem_insert_of_mem hOld)]
  · have hAdj : ¬G.Adj v x := fun h ↦
      hv (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x v).mpr h.symm, hOld⟩)
    have hNotJ : v ∉ J := fun h ↦ hv (hJ h)
    unfold siteWeight profile
    rw [selectedAt_eraseRoot, cutNeighbors_eraseRoot]
    simp [hAdj, hNotJ, hneq]

theorem siteWeight_eraseRoot_scalar_not_selected (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) {v : V} (hv : v ∉ J) :
    (c.eraseRoot x J hJ false).siteWeight v = 1 := by
  simp [siteWeight, profile, selectedAt_eraseRoot, hv, weight_zero_selected]

theorem weight_pos (s t : ℕ) : 0 < weight s t := by
  unfold weight
  split <;> norm_num

theorem spectatorWeight_pos (c : Cut G) (x : V) : 0 < c.spectatorWeight x :=
  Finset.prod_pos fun _ _ ↦ weight_pos _ _

theorem frontierWeight_pos (c : Cut G) : 0 < c.frontierWeight :=
  Finset.prod_pos fun _ _ ↦ weight_pos _ _

theorem frontierWeight_eq (c : Cut G) (x : V) :
    c.frontierWeight = c.siteWeight x * c.spectatorWeight x := by
  rw [frontierWeight, spectatorWeight, mul_comm,
    Finset.prod_erase_mul _ _ (Finset.mem_univ x)]

def matrixKeptWeight (c : Cut G) (v : V) : ℚ :=
  weight ((c.profile v).1 + 1) (c.profile v).2 / c.siteWeight v

def matrixTracedWeight (c : Cut G) (v : V) : ℚ :=
  weight (c.profile v).1 ((c.profile v).2 + 1) / c.siteWeight v

def scalarKeptWeight (c : Cut G) (v : V) : ℚ :=
  weight 1 ((c.profile v).1 + (c.profile v).2)

theorem frontierWeight_eraseRoot_matrix (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    (c.eraseRoot x J hJ true).frontierWeight =
      c.spectatorWeight x *
        ∏ v ∈ c.freshNeighbors x, if v ∈ J then c.matrixKeptWeight v else c.matrixTracedWeight v := by
  let ratio := fun v ↦ if v ∈ J then c.matrixKeptWeight v else c.matrixTracedWeight v
  have hself : x ∉ c.freshNeighbors x := fun h ↦
    G.irrefl ((G.mem_neighborFinset x x).mp (Finset.mem_sdiff.mp h).1)
  have hweight (v : V) : (c.eraseRoot x J hJ true).siteWeight v =
      (if v ≠ x then c.siteWeight v else 1) *
        (if v ∈ c.freshNeighbors x then ratio v else 1) := by
    by_cases heq : v = x
    · subst v
      simp [hself, siteWeight_removed (c.eraseRoot x J hJ true) x (Finset.mem_insert_self x c.removed)]
    · by_cases hfresh : v ∈ c.freshNeighbors x
      · have hprofile := c.profile_eraseRoot_matrix_in_fresh x J hJ hx hfresh
        have hw : c.siteWeight v ≠ 0 := (weight_pos (c.profile v).1 (c.profile v).2).ne'
        by_cases hmem : v ∈ J
        · rw [siteWeight, hprofile]
          simp [heq, hfresh, hmem, ratio, matrixKeptWeight, ← mul_div_assoc, hw]
        · rw [siteWeight, hprofile]
          simp [heq, hfresh, hmem, ratio, matrixTracedWeight, ← mul_div_assoc, hw]
      · simp [heq, hfresh, c.siteWeight_eraseRoot_matrix_off_fresh x J hJ hfresh heq]
  have herase : (Finset.univ.filter fun v : V ↦ v ≠ x) = Finset.univ.erase x := by
    ext v
    simp
  unfold frontierWeight
  simp_rw [hweight]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, herase]
  simp [spectatorWeight, ratio]

theorem frontierWeight_eraseRoot_scalar (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    (c.eraseRoot x J hJ false).frontierWeight = ∏ v ∈ J, c.scalarKeptWeight v := by
  unfold frontierWeight
  rw [← Finset.prod_subset (Finset.subset_univ J)]
  · apply Finset.prod_congr rfl
    intro v hv
    rw [siteWeight, c.profile_eraseRoot_scalar_selected x J hJ hx hv]
    rfl
  · intro v _ hv
    exact c.siteWeight_eraseRoot_scalar_not_selected x J hJ hv

def spectatorSites (c : Cut G) (x : V) : Finset V :=
  (Finset.univ.erase x).filter fun v ↦ 0 < (c.profile v).1

def neighborSpectatorSites (c : Cut G) (x : V) : Finset V :=
  (c.freshNeighbors x).filter fun v ↦ 0 < (c.profile v).1

private theorem neighborSpectatorSites_subset (c : Cut G) (x : V) :
    c.neighborSpectatorSites x ⊆ c.spectatorSites x := by
  intro v hv
  obtain ⟨hfresh, hsel⟩ := Finset.mem_filter.mp hv
  have hAdj := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hfresh).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hAdj.ne', Finset.mem_univ _⟩, hsel⟩

def hasOnlyDistantSpectators (c : Cut G) (x : V) : Bool :=
  decide (c.neighborSpectatorSites x = ∅ ∧ (c.spectatorSites x).Nonempty)

def haarRatio (c : Cut G) (v : V) : ℚ :=
  haar (c.profile v).1 (c.profile v).2 / c.siteWeight v

def spectatorHaarProduct (c : Cut G) (x : V) : ℚ :=
  ∏ v ∈ c.spectatorSites x, c.haarRatio v

def spectatorHaarBound (c : Cut G) (x : V) : ℚ :=
  (∏ v ∈ c.neighborSpectatorSites x, c.haarRatio v) *
    if c.hasOnlyDistantSpectators x then distantFactor (c.profile x).1 else 1

theorem haar_nonneg_of_mem (t : Profile) (ht : t ∈ rootTypes) :
    0 ≤ haar t.1 t.2 := by
  have checked : ∀ q ∈ rootTypes, 0 ≤ haar q.1 q.2 := by decide +kernel
  exact checked t ht

theorem spectatorRatio_nonneg (c : Cut G) (x y : V) (hy : y ∈ c.spectatorSites x)
    (hdegree : G.degree y = 4) : 0 ≤ c.haarRatio y := by
  have hr := c.rootType_mem y hdegree (Finset.mem_filter.mp hy).2
  exact div_nonneg (haar_nonneg_of_mem _ hr) (weight_pos _ _).le

theorem spectatorHaarProduct_nonneg (c : Cut G) (x : V) (hdegree : ∀ v, G.degree v = 4) :
    0 ≤ c.spectatorHaarProduct x :=
  Finset.prod_nonneg fun v hv ↦ c.spectatorRatio_nonneg x v hv (hdegree v)

theorem spectatorHaarProduct_le_bound (c : Cut G) (x : V) (hdegree : ∀ v, G.degree v = 4)
    (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1) :
    c.spectatorHaarProduct x ≤ c.spectatorHaarBound x := by
  have hnonneg v (hv : v ∈ c.spectatorSites x) : 0 ≤ c.haarRatio v :=
    c.spectatorRatio_nonneg x v hv (hdegree v)
  have hle v (hv : v ∈ c.spectatorSites x) : c.haarRatio v ≤ 1 := by
    apply (div_le_one (weight_pos _ _)).mpr
    exact initial_weight _ (c.rootType_mem v (hdegree v) (Finset.mem_filter.mp hv).2)
  by_cases hnear : c.neighborSpectatorSites x = ∅
  · by_cases hfar : (c.spectatorSites x).Nonempty
    · obtain ⟨v, hv⟩ := hfar.exists_mem
      have hone : c.spectatorHaarProduct x ≤ c.haarRatio v := by
        simpa [spectatorHaarProduct] using
          Finset.prod_le_prod_of_subset_of_le_one₀ (f := c.haarRatio)
            (Finset.singleton_subset_iff.mpr hv) hnonneg (fun w hw _ ↦ hle w hw)
      have hmaxRatio : c.haarRatio v ≤ distantFactor (c.profile x).1 := by
        unfold distantFactor
        change c.haarRatio v ≤ (rootTypes.filter fun t ↦ t.1 ≤ (c.profile x).1).fold max 0
          (fun t ↦ haar t.1 t.2 / weight t.1 t.2)
        rw [Finset.le_fold_max]
        refine Or.inr ⟨c.profile v, ?_, le_rfl⟩
        exact Finset.mem_filter.mpr ⟨c.rootType_mem v (hdegree v) (Finset.mem_filter.mp hv).2, hmax v⟩
      simpa [spectatorHaarBound, hasOnlyDistantSpectators, hnear, hfar] using hone.trans hmaxRatio
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hfar
      simp [spectatorHaarProduct, spectatorHaarBound, hasOnlyDistantSpectators, hnear, hempty]
  · simpa [spectatorHaarProduct, spectatorHaarBound, hasOnlyDistantSpectators, hnear] using
      Finset.prod_le_prod_of_subset_of_le_one₀ (f := c.haarRatio)
        (c.neighborSpectatorSites_subset x) hnonneg (fun v hv _ ↦ hle v hv)

def certificateNeighbors (c : Cut G) (x : V) (hdegree : G.degree x = 4) :
    Sym Profile (fresh (c.profile x)) :=
  ⟨(c.freshNeighbors x).val.map c.profile,
    by rw [Multiset.card_map, c.fresh_profile_eq_card x hdegree]; rfl⟩

theorem certificateNeighbors_mem (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hdegree : ∀ v, G.degree v = 4)
    (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1) :
    ∀ t ∈ c.certificateNeighbors x (hdegree x), t ∈ neighborTypes (c.profile x) := by
  intro t ht
  change t ∈ (c.freshNeighbors x).val.map c.profile at ht
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ht
  exact c.neighborType_mem x v hv hx (hdegree v) (hmax v)

private theorem certificateNeighborSpectator_multiset (c : Cut G) (x : V)
    (hx : G.degree x = 4) :
    ((c.certificateNeighbors x hx).val.filter fun t ↦ 0 < t.1) =
      (c.neighborSpectatorSites x).val.map c.profile := by
  exact Multiset.filter_map (p := fun t : Profile ↦ 0 < t.1) _ _

theorem certificate_other_mem (c : Cut G) (x : V) (hdegree : G.degree x = 4) :
    c.hasOnlyDistantSpectators x ∈ spectatorCases (c.certificateNeighbors x hdegree).val := by
  unfold spectatorCases
  rw [c.certificateNeighborSpectator_multiset x hdegree, Multiset.card_map]
  by_cases hnear : c.neighborSpectatorSites x = ∅
  · cases c.hasOnlyDistantSpectators x <;> simp [hnear]
  · simp [hasOnlyDistantSpectators, hnear]

/-- The child at a subset of fresh inputs. Intersecting with the fresh set
allows sums over the powerset without a dependent summand. -/
def child (c : Cut G) (x : V) (J : Finset V) (keep : Bool) : Cut G :=
  c.eraseRoot x (J ∩ c.freshNeighbors x) Finset.inter_subset_right keep

theorem child_eq_eraseRoot (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) :
    c.child x J keep = c.eraseRoot x J hJ keep := by
  simp [child, Finset.inter_eq_left.mpr hJ]

theorem child_far (c : Cut G) (w x : V) (t : ℕ) (h : c.Far w (t + 1))
    (hx : 0 < (c.profile x).1) (J : Finset V) (keep : Bool) :
    (c.child x J keep).Far w t :=
  eraseRoot_far h hx _ Finset.inter_subset_right keep

/-- The Hilbert--Schmidt identity projection on omitted inputs contributes
one factor (1/D=1/5) per omitted leg. -/
def choiceCoefficient (c : Cut G) (x : V) (J : Finset V) : ℚ :=
  (1 / 5) ^ ((c.freshNeighbors x) \ J).card

def scalarChoices (c : Cut G) (x : V) : Finset (Finset V) :=
  (c.freshNeighbors x).powerset.erase ∅

def matrixChoices (c : Cut G) (x : V) : Finset (Finset V) :=
  if c.spectatorSites x = ∅ then c.scalarChoices x else (c.freshNeighbors x).powerset

omit [Fintype V] in
private theorem prod_insert_or_trace (P J : Finset V) (hJ : J ⊆ P)
    (kept traced : V → ℚ) :
    (∏ v ∈ P, if v ∈ J then kept v else traced v) =
      (∏ v ∈ J, kept v) * ∏ v ∈ P \ J, traced v := by
  rw [← Finset.prod_sdiff (f := fun v ↦ if v ∈ J then kept v else traced v) hJ, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [hv]
  · apply Finset.prod_congr rfl
    intro v hv
    simp [(Finset.mem_sdiff.mp hv).2]

theorem matrix_all_choices_weight (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ (c.freshNeighbors x).powerset,
      c.choiceCoefficient x J * (c.child x J true).frontierWeight) =
      c.spectatorWeight x *
        ∏ v ∈ c.freshNeighbors x, (c.matrixKeptWeight v + c.matrixTracedWeight v / 5) := by
  rw [Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hsub := Finset.mem_powerset.mp hJ
  rw [c.child_eq_eraseRoot x J hsub, c.frontierWeight_eraseRoot_matrix x hx J hsub,
    prod_insert_or_trace _ _ hsub]
  have hprod : ∏ v ∈ c.freshNeighbors x \ J, c.matrixTracedWeight v / 5 =
      (∏ v ∈ c.freshNeighbors x \ J, c.matrixTracedWeight v) * c.choiceCoefficient x J := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, choiceCoefficient, one_mul]
  rw [hprod]
  ring

theorem scalar_all_choices_weight (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ (c.freshNeighbors x).powerset,
      c.choiceCoefficient x J * (c.child x J false).frontierWeight) =
      ∏ v ∈ c.freshNeighbors x, (c.scalarKeptWeight v + 1 / 5) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro J hJ
  have hsub := Finset.mem_powerset.mp hJ
  rw [c.child_eq_eraseRoot x J hsub, c.frontierWeight_eraseRoot_scalar x hx J hsub,
    Finset.prod_const, choiceCoefficient, mul_comm]

theorem scalar_choices_weight (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ c.scalarChoices x, c.choiceCoefficient x J * (c.child x J false).frontierWeight) =
      (∏ v ∈ c.freshNeighbors x, (c.scalarKeptWeight v + 1 / 5)) -
        (1 / 5) ^ (c.freshNeighbors x).card := by
  have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
  have hzero := Finset.sum_erase_add (c.freshNeighbors x).powerset
    (fun J ↦ c.choiceCoefficient x J * (c.child x J false).frontierWeight)
    (Finset.mem_powerset.mpr hsub)
  rw [c.scalar_all_choices_weight x hx, c.child_eq_eraseRoot x ∅ hsub,
    c.frontierWeight_eraseRoot_scalar x hx ∅ hsub] at hzero
  simp only [Finset.prod_empty, mul_one, choiceCoefficient, Finset.sdiff_empty] at hzero
  exact eq_sub_of_add_eq hzero

theorem matrix_choices_weight (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ c.matrixChoices x, c.choiceCoefficient x J * (c.child x J true).frontierWeight) =
      c.spectatorWeight x *
        ((∏ v ∈ c.freshNeighbors x, (c.matrixKeptWeight v + c.matrixTracedWeight v / 5)) -
          if c.spectatorSites x = ∅ then (1 / 5) ^ (c.freshNeighbors x).card else 0) := by
  by_cases hspec : c.spectatorSites x = ∅
  · have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
    have hmzero : ∏ v ∈ c.freshNeighbors x, c.matrixTracedWeight v = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hadj := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hv).1
      have hn : ¬0 < (c.profile v).1 := fun h ↦
        Finset.notMem_empty v (hspec ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ _⟩, h⟩)
      simp [matrixTracedWeight, siteWeight, Nat.eq_zero_of_not_pos hn, weight_zero_selected]
    have hzero := Finset.sum_erase_add (c.freshNeighbors x).powerset
      (fun J ↦ c.choiceCoefficient x J * (c.child x J true).frontierWeight)
      (Finset.mem_powerset.mpr hsub)
    rw [c.matrix_all_choices_weight x hx, c.child_eq_eraseRoot x ∅ hsub,
      c.frontierWeight_eraseRoot_matrix x hx ∅ hsub] at hzero
    simp only [Finset.notMem_empty, ite_false, hmzero, mul_one, choiceCoefficient,
      Finset.sdiff_empty] at hzero
    rw [matrixChoices, ite_eq_left hspec, ite_eq_left hspec, mul_sub, mul_comm _ ((_ / _) ^ _)]
    exact eq_sub_of_add_eq hzero
  · simpa [matrixChoices, hspec] using c.matrix_all_choices_weight x hx

private theorem certificate_guard_eq (c : Cut G) (x : V) (hdegree : G.degree x = 4) :
    (!c.hasOnlyDistantSpectators x &&
      (((c.certificateNeighbors x hdegree).val.filter fun t ↦ 0 < t.1).card == 0)) =
        decide (c.spectatorSites x = ∅) := by
  rw [c.certificateNeighborSpectator_multiset x hdegree, Multiset.card_map]
  by_cases hspec : c.spectatorSites x = ∅
  · have hn : c.neighborSpectatorSites x = ∅ :=
      Finset.subset_empty.mp (hspec ▸ c.neighborSpectatorSites_subset x)
    simp [hasOnlyDistantSpectators, hspec, hn]
  · by_cases hnear : c.neighborSpectatorSites x = ∅
    · simp [hasOnlyDistantSpectators, hnear, hspec, Finset.nonempty_iff_ne_empty]
    · simp [hasOnlyDistantSpectators, hnear, hspec]

theorem matrix_weight_eq_certificate (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hdegree : G.degree x = 4) :
    matrixCharge (c.profile x).1 (c.profile x).2 *
      (∑ J ∈ c.matrixChoices x, c.choiceCoefficient x J * (c.child x J true).frontierWeight) =
      c.spectatorWeight x * matrixTerm (c.profile x) (c.certificateNeighbors x hdegree).val
        (c.hasOnlyDistantSpectators x) := by
  rw [c.matrix_choices_weight x hx, matrixTerm, c.certificate_guard_eq x hdegree]
  have hprod :
      (((c.certificateNeighbors x hdegree).val.map fun t ↦
        (weight t.1 (t.2 + 1) / 5 + weight (t.1 + 1) t.2) / weight t.1 t.2).prod) =
        ∏ v ∈ c.freshNeighbors x, (c.matrixKeptWeight v + c.matrixTracedWeight v / 5) := by
    simp only [certificateNeighbors, Multiset.map_map, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro v _
    unfold matrixKeptWeight matrixTracedWeight siteWeight
    ring
  rw [hprod, c.fresh_profile_eq_card x hdegree]
  simp only [decide_eq_true_eq, one_div, inv_pow]
  ring

theorem scalar_weight_eq_certificate (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hdegree : G.degree x = 4) :
    (scalarCharge (c.profile x).1 (c.profile x).2 * c.spectatorWeight x *
        c.spectatorHaarBound x) *
        (∑ J ∈ c.scalarChoices x, c.choiceCoefficient x J * (c.child x J false).frontierWeight) =
      c.spectatorWeight x * scalarTerm (c.profile x) (c.certificateNeighbors x hdegree).val
        (c.hasOnlyDistantSpectators x) := by
  rw [c.scalar_choices_weight x hx, scalarTerm, c.certificateNeighborSpectator_multiset x hdegree]
  have hprod :
      (((c.certificateNeighbors x hdegree).val.map fun t ↦ 1 / 5 + weight 1 (t.1 + t.2)).prod) =
        ∏ v ∈ c.freshNeighbors x, (c.scalarKeptWeight v + 1 / 5) := by
    simp only [certificateNeighbors, Multiset.map_map]
    apply Finset.prod_congr rfl
    intro v _
    exact add_comm _ _
  rw [hprod, c.fresh_profile_eq_card x hdegree]
  have hHaar :
      (((c.neighborSpectatorSites x).val.map c.profile).map
        fun t ↦ haar t.1 t.2 / weight t.1 t.2).prod =
      ∏ v ∈ c.neighborSpectatorSites x, c.haarRatio v := by
    rw [Multiset.map_map]
    rfl
  rw [hHaar]
  simp only [spectatorHaarBound, one_div, inv_pow]
  ring

/-- Weighted projected errors for one orthogonal expansion over fresh inputs. -/
noncomputable def childErrors (c : Cut G) (x : V) (choices : Finset (Finset V))
    (keep : Bool) (error : Cut G → ℝ) : ℝ :=
  ∑ J ∈ choices, (c.choiceCoefficient x J : ℝ) * error (c.child x J keep)

private theorem childErrors_le (c : Cut G) (x : V) (choices : Finset (Finset V))
    (keep : Bool) (error : Cut G → ℝ) (K : ℝ)
    (h : ∀ J ∈ choices, error (c.child x J keep) ≤ K * ((c.child x J keep).frontierWeight : ℝ)) :
    c.childErrors x choices keep error ≤
      K * ((∑ J ∈ choices, c.choiceCoefficient x J * (c.child x J keep).frontierWeight : ℚ) : ℝ) := by
  push_cast
  rw [childErrors, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J hJ
  calc
    _ ≤ (c.choiceCoefficient x J : ℝ) * (K * ((c.child x J keep).frontierWeight : ℝ)) :=
      mul_le_mul_of_nonneg_left (h J hJ) (by unfold choiceCoefficient; positivity)
    _ = _ := by ring

private theorem childWeightSum_nonneg (c : Cut G) (x : V) (choices : Finset (Finset V)) (keep : Bool) :
    0 ≤ (∑ J ∈ choices, c.choiceCoefficient x J * (c.child x J keep).frontierWeight : ℚ) :=
  Finset.sum_nonneg fun J _ ↦ mul_nonneg (by unfold choiceCoefficient; positivity)
    (c.child x J keep).frontierWeight_pos.le

/-- Local matrix contribution from the normalized Gaussian deletion estimate. -/
noncomputable def matrixError (c : Cut G) (x : V) (error : Cut G → ℝ) : ℝ :=
  (matrixCharge (c.profile x).1 (c.profile x).2 : ℝ) *
    c.childErrors x (c.matrixChoices x) true error

/-- Local scalar contribution with the actual spectator Haar product. -/
noncomputable def scalarError (c : Cut G) (x : V) (error : Cut G → ℝ) : ℝ :=
  (scalarCharge (c.profile x).1 (c.profile x).2 : ℝ) *
    (c.spectatorWeight x : ℝ) * (c.spectatorHaarProduct x : ℝ) *
    c.childErrors x (c.scalarChoices x) false error

private theorem localCharges_nonneg (t : Profile) (h : t ∈ rootTypes) :
    0 ≤ matrixCharge t.1 t.2 ∧ 0 ≤ scalarCharge t.1 t.2 := by
  have checked : ∀ p ∈ rootTypes, 0 ≤ matrixCharge p.1 p.2 ∧ 0 ≤ scalarCharge p.1 p.2 := by
    decide +kernel
  exact checked t h

noncomputable def squaredRate : ℝ := 49 / 50

theorem sqrt_add_sq_monotone {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (Real.sqrt c + Real.sqrt d) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)) 2

private theorem scale_squared_certificate (c : Cut G) (x : V) {A B K : ℝ} (hK : 0 ≤ K)
    (hcert : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (limit (c.profile x) : ℝ)) :
    (Real.sqrt (K * (c.spectatorWeight x : ℝ) * A) +
      Real.sqrt (K * (c.spectatorWeight x : ℝ) * B)) ^ 2 ≤
      squaredRate * K * (c.frontierWeight : ℝ) := by
  have hW : 0 ≤ (c.spectatorWeight x : ℝ) := by
    exact_mod_cast (c.spectatorWeight_pos x).le
  rw [Real.sqrt_mul (mul_nonneg hK hW), Real.sqrt_mul (mul_nonneg hK hW), ← mul_add,
    mul_pow, Real.sq_sqrt (mul_nonneg hK hW)]
  calc
    _ ≤ K * (c.spectatorWeight x : ℝ) * (limit (c.profile x) : ℝ) :=
      mul_le_mul_of_nonneg_left hcert (mul_nonneg hK hW)
    _ = _ := by
      rw [c.frontierWeight_eq x, limit, squaredRate, siteWeight]
      push_cast
      ring

/-- All contact-weight estimates from the manuscript, with the local Gaussian
inequality supplied separately. The children's common scale is `K`. -/
theorem contact_deletion_step (c : Cut G) (x : V) (error : Cut G → ℝ)
    (hdegree : ∀ v, G.degree v = 4)
    (hsel : 0 < (c.profile x).1) (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1)
    (hhas : (c.freshNeighbors x).Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (hchild : ∀ J keep, error (c.child x J keep) ≤ K * ((c.child x J keep).frontierWeight : ℝ))
    (hlocal : error c ≤ (Real.sqrt (c.matrixError x error) + Real.sqrt (c.scalarError x error)) ^ 2) :
    error c ≤ squaredRate * K * (c.frontierWeight : ℝ) := by
  have hx := c.root_not_removed x hsel
  have hr := c.rootType_mem x (hdegree x) hsel
  have hi : 0 < fresh (c.profile x) := by
    rw [c.fresh_profile_eq_card x (hdegree x)]
    exact Finset.card_pos.mpr hhas
  let neighbors := c.certificateNeighbors x (hdegree x)
  let other := c.hasOnlyDistantSpectators x
  let A := (matrixTerm (c.profile x) neighbors.val other : ℝ)
  let B := (scalarTerm (c.profile x) neighbors.val other : ℝ)
  let wr := (c.spectatorWeight x : ℝ)
  let a := (matrixCharge (c.profile x).1 (c.profile x).2 : ℝ)
  let b := (scalarCharge (c.profile x).1 (c.profile x).2 : ℝ)
  have ha : 0 ≤ a := Rat.cast_nonneg.mpr (localCharges_nonneg _ hr).1
  have hb : 0 ≤ b := Rat.cast_nonneg.mpr (localCharges_nonneg _ hr).2
  have hw : 0 ≤ wr := Rat.cast_nonneg.mpr (c.spectatorWeight_pos x).le
  have hHaar : 0 ≤ (c.spectatorHaarProduct x : ℝ) := by
    exact_mod_cast c.spectatorHaarProduct_nonneg x hdegree
  have hHaar_bound : (c.spectatorHaarProduct x : ℝ) ≤ (c.spectatorHaarBound x : ℝ) := by
    exact_mod_cast c.spectatorHaarProduct_le_bound x hdegree hmax
  let matrixSum := ((∑ J ∈ c.matrixChoices x,
    c.choiceCoefficient x J * (c.child x J true).frontierWeight : ℚ) : ℝ)
  let scalarSum := ((∑ J ∈ c.scalarChoices x,
    c.choiceCoefficient x J * (c.child x J false).frontierWeight : ℚ) : ℝ)
  have hs : 0 ≤ scalarSum :=
    Rat.cast_nonneg.mpr (c.childWeightSum_nonneg x (c.scalarChoices x) false)
  have hmEq : a * matrixSum = wr * A := by
    simpa only [Rat.cast_mul] using
      congrArg (fun q : ℚ ↦ (q : ℝ)) (c.matrix_weight_eq_certificate x hx (hdegree x))
  have hsEq : b * wr * (c.spectatorHaarBound x : ℝ) * scalarSum = wr * B := by
    simpa only [Rat.cast_mul] using
      congrArg (fun q : ℚ ↦ (q : ℝ)) (c.scalar_weight_eq_certificate x hx (hdegree x))
  have hm : c.matrixError x error ≤ K * wr * A := calc
    _ ≤ a * (K * matrixSum) := mul_le_mul_of_nonneg_left
      (c.childErrors_le x _ true error K (fun J _ ↦ hchild J true)) ha
    _ = K * (a * matrixSum) := by ring
    _ = _ := by rw [hmEq, mul_assoc]
  have hsLocal : c.scalarError x error ≤ K * wr * B := calc
    _ ≤ b * wr * (c.spectatorHaarProduct x : ℝ) * (K * scalarSum) :=
      mul_le_mul_of_nonneg_left
        (c.childErrors_le x _ false error K (fun J _ ↦ hchild J false))
        (mul_nonneg (mul_nonneg hb hw) hHaar)
    _ ≤ b * wr * (c.spectatorHaarBound x : ℝ) * (K * scalarSum) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHaar_bound (mul_nonneg hb hw))
        (mul_nonneg hK hs)
    _ = K * (b * wr * (c.spectatorHaarBound x : ℝ) * scalarSum) := by ring
    _ = _ := by rw [hsEq, mul_assoc]
  have hcert : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (limit (c.profile x) : ℝ) :=
    contact_bound _ hr hi neighbors (c.certificateNeighbors_mem x hx hdegree hmax)
      other (c.certificate_other_mem x (hdegree x))
  exact hlocal.trans ((sqrt_add_sq_monotone hm hsLocal).trans
    (scale_squared_certificate c x hK hcert))

/-- A detached common output retains only the old spectators. -/
theorem detached_deletion_step (c : Cut G) (x : V) (error : Cut G → ℝ)
    (hdegree : G.degree x = 4) (hsel : 0 < (c.profile x).1)
    (hno : c.freshNeighbors x = ∅) (K : ℝ) (hK : 0 ≤ K)
    (hchild : error (c.child x ∅ true) ≤ K * ((c.child x ∅ true).frontierWeight : ℝ))
    (hlocal : error c ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) * error (c.child x ∅ true)) :
    error c ≤ squaredRate * K * (c.frontierWeight : ℝ) := by
  have hx := c.root_not_removed x hsel
  have hr := c.rootType_mem x hdegree hsel
  have hi : fresh (c.profile x) = 0 := by rw [c.fresh_profile_eq_card x hdegree, hno, Finset.card_empty]
  have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
  have hw : (c.child x ∅ true).frontierWeight = c.spectatorWeight x := by
    rw [c.child_eq_eraseRoot x ∅ hsub, c.frontierWeight_eraseRoot_matrix x hx ∅ hsub, hno]
    simp
  have hf : 0 ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) := by
    exact_mod_cast haar_nonneg_of_mem _ hr
  have hf' : (haar (c.profile x).1 (c.profile x).2 : ℝ) ≤ (limit (c.profile x) : ℝ) := by
    exact_mod_cast detached_bound _ hr hi
  have hw' : 0 ≤ (c.spectatorWeight x : ℝ) := by
    exact_mod_cast (c.spectatorWeight_pos x).le
  calc
    _ ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) * error (c.child x ∅ true) := hlocal
    _ ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) * (K * (c.spectatorWeight x : ℝ)) := by
      rw [← hw]
      exact mul_le_mul_of_nonneg_left hchild hf
    _ ≤ (limit (c.profile x) : ℝ) * (K * (c.spectatorWeight x : ℝ)) :=
      mul_le_mul_of_nonneg_right hf' (mul_nonneg hK hw')
    _ = _ := by
      rw [c.frontierWeight_eq x, limit, squaredRate, siteWeight]
      push_cast
      ring

/-- The analytic inputs needed to propagate the squared frontier bound. The
local inequalities compare the same tensor draw under both activity profiles,
and apply to a common active or inactive site distinct from the changed site. -/
structure LocalSectorBounds (w : V) (error : Cut G → ℝ) : Prop where
  initial : ∀ c, error c ≤ 4 * (c.frontierWeight : ℝ)
  empty : ∀ c, c.selected = ∅ → error c ≤ 0
  contact : ∀ c x, x ≠ w → 0 < (c.profile x).1 →
    (∀ v, (c.profile v).1 ≤ (c.profile x).1) → (c.freshNeighbors x).Nonempty →
    error c ≤ (Real.sqrt (c.matrixError x error) + Real.sqrt (c.scalarError x error)) ^ 2
  detached : ∀ c x, x ≠ w → 0 < (c.profile x).1 → c.freshNeighbors x = ∅ →
    error c ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) * error (c.child x ∅ true)

/-- The distance induction uses the same maximal-root geometry for any
nonnegative frontier weight and any verified local deletion inequality. -/
theorem distance_decay_of_deletion (w : V) (error weight : Cut G → ℝ) (C rate : ℝ)
    (hC : 0 ≤ C) (hrate : 0 ≤ rate) (hweight : ∀ c, 0 ≤ weight c)
    (initial : ∀ c, error c ≤ C * weight c)
    (empty : ∀ c, c.selected = ∅ → error c ≤ 0)
    (step : ∀ (c : Cut G) (x : V), x ≠ w → 0 < (c.profile x).1 →
      (∀ v, (c.profile v).1 ≤ (c.profile x).1) → ∀ K : ℝ, 0 ≤ K →
      (∀ J keep, error (c.child x J keep) ≤ K * weight (c.child x J keep)) →
      error c ≤ rate * K * weight c)
    (t : ℕ) (c : Cut G) (hfar : c.Far w t) :
    error c ≤ C * weight c * rate ^ t := by
  induction t generalizing c with
  | zero => simpa only [pow_zero, mul_one] using initial c
  | succ t ih =>
    by_cases hnonempty : c.selected.Nonempty
    · obtain ⟨x, hx, hmax⟩ := c.exists_maximal_root hnonempty
      have hne : x ≠ w := by
        rintro rfl
        have h := root_far hfar hx
        rw [SimpleGraph.dist_self] at h
        omega
      let K := C * rate ^ t
      have hchild (J : Finset V) (keep : Bool) :
          error (c.child x J keep) ≤ K * weight (c.child x J keep) := by
        have h := ih _ (c.child_far w x t hfar hx J keep)
        simpa only [K, mul_right_comm] using h
      calc
        _ ≤ rate * K * weight c := step c x hne hx hmax K (mul_nonneg hC (pow_nonneg hrate _)) hchild
        _ = _ := by rw [pow_succ]; dsimp only [K]; ring
    · exact (empty c (Finset.not_nonempty_iff_eq_empty.mp hnonempty)).trans
        (mul_nonneg (mul_nonneg hC (hweight c)) (pow_nonneg hrate _))

/-- The distance induction at the end of the proof of the bond-five theorem. -/
theorem projected_frontier_decay (hdegree : ∀ v, G.degree v = 4) (w : V)
    (error : Cut G → ℝ) (hlocal : LocalSectorBounds w error)
    (t : ℕ) (c : Cut G) (hfar : c.Far w t) :
    error c ≤ 4 * (c.frontierWeight : ℝ) * squaredRate ^ t := by
  refine distance_decay_of_deletion w error (fun c ↦ (c.frontierWeight : ℝ)) 4 squaredRate
    (by norm_num) (by norm_num [squaredRate]) (fun c ↦ Rat.cast_nonneg.mpr c.frontierWeight_pos.le)
    hlocal.initial hlocal.empty ?_ t c hfar
  intro c x hne hsel hmax K hK hchild
  by_cases hfresh : (c.freshNeighbors x).Nonempty
  · exact c.contact_deletion_step x error hdegree hsel hmax hfresh K hK hchild
      (hlocal.contact c x hne hsel hmax hfresh)
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hfresh
    exact c.detached_deletion_step x error (hdegree x) hsel hzero K hK (hchild ∅ true)
      (hlocal.detached c x hne hsel hzero)

def emptyCut (G : SimpleGraph V) : Cut G where
  removed := ∅
  selected := ∅
  valid := by simp

theorem emptyCut_freshNeighbors (v : V) :
    (emptyCut G).freshNeighbors v = G.neighborFinset v := by
  simp [emptyCut, freshNeighbors]

theorem emptyCut_profile (v : V) : (emptyCut G).profile v = (0, 0) := by
  simp [emptyCut, profile, cutNeighbors, selectedAt]

/-- Delete just the hole and select some of its newly exposed legs. -/
def oneHoleSector (v : V) (J : Finset V) : Cut G :=
  (emptyCut G).child v J false

theorem oneHoleSector_frontierWeight (v : V) (J : Finset V) (hJ : J ⊆ G.neighborFinset v) :
    (oneHoleSector (G := G) v J).frontierWeight = (581 / 1000 : ℚ) ^ J.card := by
  have hsub : J ⊆ (emptyCut G).freshNeighbors v := by
    simpa only [emptyCut_freshNeighbors] using hJ
  rw [oneHoleSector, child_eq_eraseRoot _ v J hsub,
    frontierWeight_eraseRoot_scalar _ v (by simp [emptyCut]) J hsub]
  simp [scalarKeptWeight, emptyCut_profile, weight, div_pow]

theorem oneHoleSector_far (w v : V) (J : Finset V) (t : ℕ) (h : t + 1 ≤ G.dist w v) :
    (oneHoleSector (G := G) v J).Far w t := by
  intro e he
  change e ∈ (if false then _ else ∅) ∪
      (J ∩ (emptyCut G).freshNeighbors v).image (fun z ↦ (z, v)) at he
  simp only [Bool.false_eq_true, ite_false, Finset.empty_union, Finset.mem_image] at he
  obtain ⟨z, hz, rfl⟩ := he
  have hn : z ∈ G.neighborFinset v := by
    simpa only [emptyCut_freshNeighbors] using (Finset.mem_inter.mp hz).2
  have ha := ((G.mem_neighborFinset v z).mp hn).symm
  have hd := ha.reachable.dist_triangle_right w
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at hd
  change t ≤ G.dist w z
  omega

theorem one_hole_projected_frontier_decay (hdegree : ∀ v, G.degree v = 4) (w v : V)
    (error : Cut G → ℝ) (hlocal : LocalSectorBounds w error)
    (t : ℕ) (h : t + 1 ≤ G.dist w v) (J : Finset V) (hJ : J ⊆ G.neighborFinset v) :
    error (oneHoleSector v J) ≤ 4 * (581 / 1000 : ℝ) ^ J.card * squaredRate ^ t := by
  have hbound := projected_frontier_decay hdegree w error hlocal t (oneHoleSector v J)
    (oneHoleSector_far w v J t h)
  rw [oneHoleSector_frontierWeight v J hJ] at hbound
  push_cast at hbound
  exact hbound

/-- The nonempty sectors of the four exposed legs at the initial hole.
Their full coefficient sum is strictly below one. -/
theorem one_hole_sector_sum (hdegree : ∀ v, G.degree v = 4) (w v : V)
    (error : Cut G → ℝ) (hlocal : LocalSectorBounds w error)
    (t : ℕ) (h : t + 1 ≤ G.dist w v) :
    (∑ J ∈ (G.neighborFinset v).powerset.erase ∅,
      (1 / 5 : ℝ) ^ ((G.neighborFinset v) \ J).card * error (oneHoleSector v J)) ≤
      4 * ((581 / 1000 + 1 / 5) ^ 4 - (1 / 5) ^ 4) * squaredRate ^ t := by
  let K := 4 * squaredRate ^ t
  have hs : ∀ J ∈ (emptyCut G).scalarChoices v,
      error ((emptyCut G).child v J false) ≤
        K * (((emptyCut G).child v J false).frontierWeight : ℝ) := by
    intro J _
    have hJ := projected_frontier_decay hdegree w error hlocal t _
      (oneHoleSector_far w v J t h)
    simpa only [K, oneHoleSector, mul_right_comm] using hJ
  have hp : (∑ J ∈ (emptyCut G).scalarChoices v,
      (emptyCut G).choiceCoefficient v J * ((emptyCut G).child v J false).frontierWeight) =
      ((581 / 1000 + 1 / 5) ^ 4 - (1 / 5) ^ 4 : ℚ) := by
    rw [scalar_choices_weight _ v (by simp [emptyCut]), emptyCut_freshNeighbors]
    have hcard : (G.neighborFinset v).card = 4 := hdegree v
    simp [scalarKeptWeight, emptyCut_profile, weight, hcard]
  have hsum := childErrors_le (emptyCut G) v ((emptyCut G).scalarChoices v) false error K hs
  rw [hp] at hsum
  simp only [childErrors, scalarChoices, emptyCut_freshNeighbors, choiceCoefficient, Rat.cast_pow,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add] at hsum
  simpa only [K, oneHoleSector, mul_right_comm] using hsum

theorem one_hole_weight_lt_one : (581 / 1000 + 1 / 5 : ℚ) ^ 4 - (1 / 5) ^ 4 < 1 := by
  norm_num

end Cut

end PEPSProofs.FrontierFive

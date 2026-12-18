import PEPSProofs.LowCornerGeometry
import PEPSProofs.LowCornerTableLemmas

/-! Translation of the geometric cut into the multiset certificate.
Distant spectators may gain a turn after a deletion, which can only
decrease the table factor. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open UniformFrontier (haar)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} {c : Cut G} {x v : V} {J : Finset V}

def coded (c : Cut G) (x : V) (s : Finset V) : Grades := s.val.map (code c x)

def localHaar (D p : ℕ) (c : Cut G) (v : V) : ℚ :=
  haar D p (c.profile v).1 (c.profile v).2

def product (D p : ℕ) (c : Cut G) (s : Finset V) : ℚ := ∏ v ∈ s, localHaar D p c v

def weight (D p : ℕ) (c : Cut G) : ℚ :=
  product D p c (sites c) * factor D (labels c (sites c))

theorem labels_le (grid : Grid G) (c : Cut G) (s : Finset V) :
    ∀ z ∈ labels c s, z ≤ 4 := by
  intro z hz
  obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hz
  exact grade_le grid c v

theorem labels_union (c : Cut G) {s u : Finset V} (h : Disjoint s u) :
    labels c (s ∪ u) = labels c s + labels c u := by
  rw [labels, Finset.union_val, ← Multiset.add_eq_union_iff_disjoint.mpr
    (Finset.disjoint_val.mpr h), Multiset.map_add]
  rfl

theorem labels_insert (c : Cut G) {s : Finset V} (hx : x ∉ s) :
    labels c (insert x s) = grade c x ::ₘ labels c s := by
  rw [labels, Finset.insert_val_of_notMem hx, Multiset.map_cons]
  rfl

theorem filtered_codes (grid : Grid G) (c : Cut G) (x : V) (q : Finset V) :
    (coded c x q).filter (4 < ·) = coded c x (old c q) := by
  rw [coded, Multiset.filter_map, coded, old, Finset.filter_val]
  exact congrArg (Multiset.map (code c x)) (Multiset.filter_congr fun z _ ↦ old_code grid c x z)

theorem old_labels (grid : Grid G) (hx : x ∈ sites c) :
    labels c (old c (c.freshNeighbors x)) = oldGrades (legs c x) := by
  change _ = oldGrades (coded c x (c.freshNeighbors x))
  rw [oldGrades, filtered_codes grid, coded, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v hv
  obtain ⟨hf, hs⟩ := Finset.mem_filter.mp hv
  simp [code, hs, neighbor_grade hx hf]

theorem root_labels (grid : Grid G) (hx : x ∈ sites c) :
    labels c (sites c) = (grade c x ::ₘ oldGrades (legs c x)) + labels c (remote c x) := by
  have hn : x ∉ c.spectatorSites x := by simp [mem_spectator]
  rw [root_split hx, labels_insert c hn, spectator_split, labels_union c (old_disjoint c x _ le_rfl),
    old_labels grid hx, Multiset.cons_add]

theorem fresh_labels (grid : Grid G) (hx : x ∈ sites c) {s : Finset V}
    (hs : s ⊆ c.freshNeighbors x) (J : Finset V) (keep : Bool) :
    labels (c.child x J keep) s = (coded c x s).map nextGrade := by
  rw [coded, Multiset.map_map]
  exact Multiset.map_congr rfl fun v hv ↦ (nextGrade_code grid hx (hs hv) J keep).symm

theorem remote_monotone (grid : Grid G) (dims : Pair D p)
    {r : Finset V} (hr : r ⊆ remote c x) (J : Finset V) (m : Grades) (hm : ∀ z ∈ m, z ≤ 4) :
    factor D (m + labels (c.child x J true) r) ≤ factor D (m + labels c r) := by
  induction r using Finset.induction_on generalizing m with
  | empty => simp [labels]
  | @insert v r hv ih =>
    have hvr := hr (Finset.mem_insert_self v r)
    have hrr : r ⊆ remote c x := fun _ hu ↦ hr (Finset.mem_insert_of_mem hu)
    rw [labels_insert _ hv, labels_insert _ hv, Multiset.add_cons, Multiset.add_cons]
    have h₁ : ∀ z ∈ grade c v ::ₘ m, z ≤ 4 := by
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact grade_le grid c v
      · exact hm z hz
    have hi := ih hrr _ h₁
    rw [Multiset.cons_add, Multiset.cons_add] at hi
    refine le_trans ?_ hi
    rcases remote_grade hvr J with h | ⟨h,h'⟩
    · rw [h]
    · rw [h,h']
      apply (factor_facts dims _ ?_).2.2.1
      intro z hz
      exact (Multiset.mem_add.mp hz).elim (hm z) (labels_le grid _ _ z)

theorem local_bounds (grid : Grid G) (dims : Pair D p) (hv : v ∈ sites c) :
    0 < localHaar D p c v ∧ localHaar D p c v * tilt D (grade c v) ≤ 1 := by
  have hn := (cutDegree_eq c v).symm.trans (cutCount_grade (cutDegree_pos hv)).symm
  obtain ⟨h,h',_⟩ := haar_facts dims (mem_sites.mp hv) hn (grade_le grid c v)
  exact ⟨h, h'⟩

theorem product_pos (grid : Grid G) (dims : Pair D p) {s : Finset V} (hs : s ⊆ sites c) :
    0 < product D p c s := by
  exact Finset.prod_pos fun _ h ↦ (local_bounds grid dims (hs h)).1

theorem weight_bounds (grid : Grid G) (dims : Pair D p) (c : Cut G) :
    0 ≤ weight D p c ∧ weight D p c ≤ 1 := by
  have hp := product_pos grid dims (c := c) (s := sites c) le_rfl
  have hf := (factor_facts dims _ (labels_le grid c (sites c))).1
  refine ⟨mul_nonneg hp.le (factor_nonneg _ _), (mul_le_mul_of_nonneg_left hf hp.le).trans ?_⟩
  rw [largeWeight, labels, Multiset.map_map]
  change (∏ v ∈ sites c, localHaar D p c v) * (∏ v ∈ sites c, tilt D (grade c v)) ≤ 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_one₀
    (fun v hv ↦ mul_nonneg (local_bounds grid dims hv).1.le (zero_le_one.trans (tilt_ge_one _ _)))
    (fun v hv ↦ (local_bounds grid dims hv).2)

theorem matrixFactor_le (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) {tail : Bool} {b : Grades} {s : ℚ}
    (hc : ∀ m : Grades, (∀ z ∈ m, z ≤ 4) →
      factor D (m + labels c (remote c x)) ≤ s * cap D tail b m) :
    factor D (labels (c.child x J true) (sites (c.child x J true))) ≤
      s * branchFactor D tail true b (coded c x (c.freshNeighbors x \ J)) (coded c x J) := by
  have hd := matrix_disjoint hJ
  rw [matrix_sites hJ, labels_union _ hd.2]
  refine (remote_monotone grid dims le_rfl J _ (labels_le grid _ _)).trans
    ((hc _ (labels_le grid _ _)).trans_eq ?_)
  have hm : old c (c.freshNeighbors x \ J) ⊆ c.freshNeighbors x :=
    fun _ hv ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  rw [labels_union _ hd.1, fresh_labels grid hx hm, fresh_labels grid hx hJ,
    branchFactor, ite_eq_left rfl, filtered_codes grid]

theorem scalarFactor_eq (D : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) (tail : Bool) (b : Grades) :
    factor D (labels (c.child x J false) (sites (c.child x J false))) =
      branchFactor D tail false b (coded c x (c.freshNeighbors x \ J)) (coded c x J) := by
  rw [scalar_sites hJ, fresh_labels grid hx hJ]
  rfl

theorem next_haar (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hv : v ∈ c.freshNeighbors x) :
    haar D p 1 (nextGrade (code c x v) - 1) = haar D p 1 (cutDegree c v) := by
  have hn := cutDegree_child hx hv ∅ true
  have hh := cutCount_grade (show 0 < cutDegree (c.child x ∅ true) v by omega)
  rw [nextGrade_code grid hx hv ∅ true]
  unfold cutCount at hh
  congr 1
  omega

theorem matrix_old_haar (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) (hv : v ∈ c.freshNeighbors x) (hs : v ∈ sites c)
    (q : Bool) (hq : q = true ↔ v ∈ J) :
    localHaar D p (c.child x J true) v =
      localHaar D p c v * legCost D p true q (code c x v) := by
  have hn := (cutDegree_eq c v).symm.trans (cutCount_grade (cutDegree_pos hs)).symm
  have hi : (c.profile v).1 + (c.profile v).2 < 4 := by
    have h := cutDegree_sum grid c v
    have h' := Finset.card_pos.mpr ⟨x, backFresh hx hv⟩
    rw [cutDegree_eq] at h
    omega
  have h := (haar_facts dims (mem_sites.mp hs) hn (grade_le grid c v)).2.2 hi
  have hc : true = true ∧ 4 < code c x v := ⟨rfl, (old_code grid c x v).mpr hs⟩
  rw [localHaar, c.child_eq_eraseRoot x J hJ, c.profile_eraseRoot_matrix_in_fresh x J hJ
    (c.root_not_removed x (mem_sites.mp hx)) hv, legCost,
    ite_eq_left hc, code, ite_eq_left hs, Nat.add_sub_cancel_left,
    cutDegree_eq, localHaar]
  cases q
  · rw [ite_eq_right (fun hvj ↦ Bool.false_ne_true (hq.mpr hvj))]
    exact h.1.symm
  · rw [ite_eq_left (hq.mp rfl)]
    exact h.2.symm

theorem matrix_new_haar (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) (hv : v ∈ J) (hs : v ∉ sites c) :
    localHaar D p (c.child x J true) v = legCost D p true true (code c x v) := by
  have ho : (c.profile v).1 = 0 := Nat.eq_zero_of_not_pos (mt mem_sites.mpr hs)
  have hle := mt (old_code grid c x v).mp hs
  rw [localHaar, c.child_eq_eraseRoot x J hJ, c.profile_eraseRoot_matrix_in_fresh x J hJ
    (c.root_not_removed x (mem_sites.mp hx)) (hJ hv), ite_eq_left hv, legCost,
    ite_eq_right (fun h ↦ hle h.2), ite_eq_left rfl, next_haar D p grid hx (hJ hv), cutDegree_eq, ho]
  simp

theorem scalar_haar (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) (hv : v ∈ J) :
    localHaar D p (c.child x J false) v = legCost D p false true (code c x v) := by
  rw [localHaar, c.child_eq_eraseRoot x J hJ, c.profile_eraseRoot_scalar_selected x J hJ
    (c.root_not_removed x (mem_sites.mp hx)) hv, legCost,
    ite_eq_right (fun h ↦ Bool.false_ne_true h.1), ite_eq_left rfl, next_haar D p grid hx (hJ hv),
    cutDegree_eq]

theorem matrix_product (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) :
    product D p (c.child x J true) (sites (c.child x J true)) =
      product D p c (c.spectatorSites x) *
        (((coded c x (c.freshNeighbors x \ J)).map (legCost D p true false)).prod *
         ((coded c x J).map (legCost D p true true)).prod) := by
  let P := c.freshNeighbors x
  let T := c.child x J true
  have hsplit : product D p c (old c P) =
      product D p c (old c (P \ J)) * product D p c (old c J) := by
    simp only [product, old, Finset.prod_filter]
    exact (Finset.prod_sdiff hJ).symm
  have hremote : product D p T (remote c x) = product D p c (remote c x) := by
    exact Finset.prod_congr rfl fun v hv ↦ by
      dsimp only [T, localHaar]
      rw [remote_profile hv]
  have htrace : product D p T (old c (P \ J)) = product D p c (old c (P \ J)) *
      ((coded c x (P \ J)).map (legCost D p true false)).prod := by
    rw [coded, Multiset.map_map]
    simp only [product, old, Finset.prod_filter]
    change _ = _ * ∏ v ∈ P \ J, legCost D p true false (code c x v)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨hf, hn⟩ := Finset.mem_sdiff.mp hv
    by_cases hs : v ∈ sites c
    · rw [ite_eq_left hs, ite_eq_left hs]
      exact matrix_old_haar grid dims hx hJ hf hs false (by simp [hn])
    · simp [hs, legCost, (old_code grid c x v)]
  have hkept : product D p T J = product D p c (old c J) *
      ((coded c x J).map (legCost D p true true)).prod := by
    rw [coded, Multiset.map_map]
    simp only [product, old, Finset.prod_filter]
    change _ = _ * ∏ v ∈ J, legCost D p true true (code c x v)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    by_cases hs : v ∈ sites c
    · rw [ite_eq_left hs]
      exact matrix_old_haar grid dims hx hJ (hJ hv) hs true (by simp [hv])
    · rw [ite_eq_right hs, one_mul]
      exact matrix_new_haar D p grid hx hJ hv hs
  have hprod (d : Cut G) {s r : Finset V} (hd : Disjoint s r) :
      product D p d (s ∪ r) = product D p d s * product D p d r := Finset.prod_union hd
  have hd := matrix_disjoint hJ
  rw [matrix_sites hJ, hprod _ hd.2, hprod _ hd.1, hremote, htrace, hkept,
    spectator_split, hprod _ (old_disjoint c x _ le_rfl), hsplit]
  dsimp only [P]
  ring

theorem scalar_product (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) :
    product D p (c.child x J false) (sites (c.child x J false)) =
      ((coded c x (c.freshNeighbors x \ J)).map (legCost D p false false)).prod *
      ((coded c x J).map (legCost D p false true)).prod := by
  have h0 : legCost D p false false = (fun _ ↦ 1) := by funext z; simp [legCost]
  rw [h0, Multiset.prod_map_one, one_mul, scalar_sites hJ, coded, Multiset.map_map]
  exact Finset.prod_congr rfl fun v hv ↦ scalar_haar D p grid hx hJ hv

theorem matrix_weight (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) {tail : Bool} {b : Grades} {s : ℚ}
    (hc : ∀ m : Grades, (∀ z ∈ m, z ≤ 4) →
      factor D (m + labels c (remote c x)) ≤ s * cap D tail b m) :
    weight D p (c.child x J true) ≤ product D p c (c.spectatorSites x) * s *
      term D p tail true b (coded c x (c.freshNeighbors x \ J)) (coded c x J) := by
  have hp := product_pos grid dims (c := c.child x J true) (s := sites _) le_rfl
  refine (mul_le_mul_of_nonneg_left (matrixFactor_le grid dims hx hJ hc) hp.le).trans_eq ?_
  rw [matrix_product grid dims hx hJ, term]
  ring

theorem scalar_weight (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c)
    (hJ : J ⊆ c.freshNeighbors x) (tail : Bool) (b : Grades) :
    weight D p (c.child x J false) =
      term D p tail false b (coded c x (c.freshNeighbors x \ J)) (coded c x J) := by
  rw [weight, scalarFactor_eq D grid hx hJ tail b, scalar_product D p grid hx hJ]
  rfl

theorem root_weight (D p : ℕ) (grid : Grid G) (hx : x ∈ sites c) :
    weight D p c = localHaar D p c x * product D p c (c.spectatorSites x) *
      factor D ((grade c x ::ₘ oldGrades (legs c x)) + labels c (remote c x)) := by
  have hn : x ∉ c.spectatorSites x := by simp [mem_spectator]
  rw [weight, root_labels grid hx, root_split hx, product, Finset.prod_insert hn]
  rfl

theorem detached_weight (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    (he : c.freshNeighbors x = ∅) :
    localHaar D p c x * weight D p (c.child x ∅ true) ≤ rate * weight D p c := by
  have hg : grade c x = 4 := by
    have hn := cutDegree_sum grid c x
    rw [he, Finset.card_empty, add_zero] at hn
    simp [grade, hn]
  have ho : oldGrades (legs c x) = 0 := by simp [oldGrades, legs, he]
  have hs : sites (c.child x ∅ true) = remote c x := by
    rw [matrix_sites (Finset.empty_subset _), he]
    simp [old]
  have hp : product D p (c.child x ∅ true) (sites (c.child x ∅ true)) =
      product D p c (c.spectatorSites x) := by
    simpa [coded, he] using matrix_product grid dims hx (Finset.empty_subset _)
  have hb : factor D (labels (c.child x ∅ true) (remote c x)) ≤
      factor D (labels c (remote c x)) := by
    simpa using remote_monotone grid dims le_rfl ∅ 0 (by simp) (c := c) (x := x)
  have hc := hb.trans (factor_facts dims _ (labels_le grid c (remote c x))).2.2.2
  have hpos := product_pos grid dims (c := c) (s := c.spectatorSites x)
    (fun _ hv ↦ (mem_spectator.mp hv).2)
  rw [root_weight D p grid hx, hg, ho, Multiset.cons_add, zero_add, weight, hp, hs, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc
    (mul_pos (local_bounds grid dims hx).1 hpos).le).trans_eq (by ring)

end PEPSProofs.LowCorner

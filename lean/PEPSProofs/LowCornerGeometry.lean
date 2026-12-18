import PEPSProofs.LowCornerTableTypes
import PEPSProofs.FrontierInduction

/-! Geometry of the one-step frontier certificate. The only property of
squares needed here is that two distinct outgoing directions cannot both
be opposite to one fixed incoming direction. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Opposite (G : SimpleGraph V) (x y z : V) : Prop :=
  ∀ u, G.Adj y u → G.Adj z u → u = x

structure Grid (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  degree : ∀ x, G.degree x = 4
  unique : ∀ x y z w, G.Adj x y → G.Adj x z → G.Adj x w →
    Opposite G x y z → Opposite G x y w → z = w

def sites (c : Cut G) : Finset V := c.selected.image Prod.fst

def cutDegree (c : Cut G) (v : V) : ℕ := (c.cutNeighbors v).card

def turns (c : Cut G) (v : V) : Prop := ∃ u ∈ c.freshNeighbors v, 0 < cutDegree c u

instance (c : Cut G) (v : V) : Decidable (turns c v) := by unfold turns; infer_instance

def grade (c : Cut G) (v : V) : ℕ :=
  if cutDegree c v = 1 then (if turns c v then 1 else 0) else cutDegree c v

def remote (c : Cut G) (x : V) : Finset V := c.spectatorSites x \ c.freshNeighbors x

def code (c : Cut G) (x v : V) : ℕ :=
  if v ∈ sites c then 4 + cutDegree c v else grade (c.child x ∅ true) v

def legs (c : Cut G) (x : V) : Grades := (c.freshNeighbors x).val.map (code c x)

def labels (c : Cut G) (s : Finset V) : Grades := s.val.map (grade c)

def MaxGrade (c : Cut G) (x : V) : Prop :=
  ∀ v ∈ sites c, grade c v ≤ grade c x

variable {c : Cut G} {x v : V} {J : Finset V}

theorem mem_sites : v ∈ sites c ↔ 0 < (c.profile v).1 := by
  constructor
  · intro h
    obtain ⟨⟨y,z⟩, hy, rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hy⟩
  · intro h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h
    exact Finset.mem_image.mpr ⟨(v,z), Cut.mem_selectedAt.mp hz, rfl⟩

theorem cutDegree_eq (c : Cut G) (v : V) : cutDegree c v = (c.profile v).1 + (c.profile v).2 := by
  exact (c.profile_sum v).symm

theorem cutDegree_pos (hx : x ∈ sites c) : 0 < cutDegree c x := by
  rw [cutDegree_eq]
  exact (mem_sites.mp hx).trans_le (Nat.le_add_right _ _)

theorem cutDegree_sum (grid : Grid G) (c : Cut G) (v : V) :
    cutDegree c v + (c.freshNeighbors v).card = 4 := by
  rw [cutDegree_eq, c.profile_fresh_sum, grid.degree]

theorem grade_le (grid : Grid G) (c : Cut G) (v : V) : grade c v ≤ 4 := by
  have h := cutDegree_sum grid c v
  unfold grade
  split_ifs <;> omega

theorem cutCount_grade (h : 0 < cutDegree c v) : cutCount (grade c v) = cutDegree c v := by
  unfold cutCount grade
  split_ifs <;> omega

theorem fresh_adj (h : v ∈ c.freshNeighbors x) : G.Adj x v := by
  exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1

theorem backFresh (hx : x ∈ sites c) (hv : v ∈ c.freshNeighbors x) :
    x ∈ c.freshNeighbors v := by
  exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (fresh_adj hv).symm,
    c.root_not_removed x (mem_sites.mp hx)⟩

theorem neighbor_grade (hx : x ∈ sites c) (hv : v ∈ c.freshNeighbors x) :
    grade c v = cutDegree c v := by
  have hp : turns c v := ⟨x, backFresh hx hv, cutDegree_pos hx⟩
  unfold grade
  split_ifs <;> simp_all

theorem cutDegree_child (hx : x ∈ sites c) (hv : v ∈ c.freshNeighbors x)
    (J : Finset V) (keep : Bool) : cutDegree (c.child x J keep) v = cutDegree c v + 1 := by
  have hh : x ∉ c.cutNeighbors v := fun h ↦
    c.root_not_removed x (mem_sites.mp hx) (Finset.mem_inter.mp h).2
  rw [cutDegree, Cut.child, Cut.cutNeighbors_eraseRoot, ite_eq_left (fresh_adj hv).symm,
    Finset.card_insert_of_notMem hh]
  rfl

theorem child_grade (c : Cut G) (x v : V) (J : Finset V) (keep : Bool) :
    grade (c.child x J keep) v = grade (c.child x ∅ true) v := by
  rfl

theorem nextGrade_code (grid : Grid G) (hx : x ∈ sites c) (hv : v ∈ c.freshNeighbors x)
    (J : Finset V) (keep : Bool) :
    nextGrade (code c x v) = grade (c.child x J keep) v := by
  rw [child_grade, code]
  by_cases hs : v ∈ sites c
  · have h := cutDegree_pos hs
    rw [ite_eq_left hs, nextGrade, ite_eq_left (by omega), grade, cutDegree_child hx hv,
      ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right hs, nextGrade]
    rw [ite_eq_right (not_lt.mpr (grade_le grid (c.child x ∅ true) v))]

theorem old_code (grid : Grid G) (c : Cut G) (x v : V) :
    4 < code c x v ↔ v ∈ sites c := by
  by_cases hs : v ∈ sites c
  · simp [code, hs, cutDegree_pos hs]
  · simp [code, hs, not_lt.mpr (grade_le grid (c.child x ∅ true) v)]

theorem code_bound (grid : Grid G) (hx : x ∈ sites c) (hm : MaxGrade c x)
    (hv : v ∈ c.freshNeighbors x) : code c x v ≤ legLimit (grade c x) := by
  have hd := cutDegree_sum grid c v
  have hf := Finset.card_pos.mpr ⟨x, backFresh hx hv⟩
  have h0 := cutCount_grade (cutDegree_pos hx)
  have hmax : v ∈ sites c → cutDegree c v ≤ grade c x := by
    rw [← neighbor_grade hx hv]
    exact hm v
  unfold legLimit
  split
  · rename_i he
    have hn : cutDegree c x = 1 := by rw [← h0, he]; rfl
    have ht : ¬ turns c x := by
      intro h
      simp [grade, hn, h] at he
    have hz : cutDegree c v = 0 := Nat.eq_zero_of_not_pos fun h ↦ ht ⟨v, hv, h⟩
    have hs : v ∉ sites c := fun h ↦ (cutDegree_pos h).ne' hz
    rw [code, ite_eq_right hs, grade, cutDegree_child hx hv, hz]
    split_ifs <;> omega
  · unfold code
    split
    · rename_i hs
      specialize hmax hs
      omega
    · have hl := grade_le grid (c.child x ∅ true) v
      omega

theorem opposite_of_zero (hx : x ∈ sites c) (hv : v ∈ c.freshNeighbors x)
    (hz : code c x v = 0) {y : V} (hy : y ∈ c.cutNeighbors x) : Opposite G x y v := by
  have hc : grade (c.child x ∅ true) v = 0 := by
    unfold code at hz
    split at hz
    · omega
    · exact hz
  have h0 : cutDegree c v = 0 ∧ ¬ turns (c.child x ∅ true) v := by
    rw [grade, cutDegree_child hx hv] at hc
    split_ifs at hc
    exact ⟨by omega, by assumption⟩
  intro u hyu hvu
  by_contra hne
  have hnu : u ∉ c.removed := by
    intro hu
    have hp : 0 < cutDegree c v := Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvu, hu⟩⟩
    exact hp.ne' h0.1
  have huf : u ∈ (c.child x ∅ true).freshNeighbors v :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hvu,
      fun h ↦ (Finset.mem_insert.mp h).elim hne hnu⟩
  exact h0.2 ⟨u, huf, Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr hyu.symm, Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩⟩

theorem zero_count (grid : Grid G) (hx : x ∈ sites c) :
    (legs c x).count 0 ≤ (if grade c x ≤ 1 then 1 else 0) := by
  let Z := (c.freshNeighbors x).filter fun v ↦ 0 = code c x v
  have he : (legs c x).count 0 = Z.card := by
    rw [legs, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [he]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (cutDegree_pos hx)
  have hadj {u : V} (hu : u ∈ c.cutNeighbors x) : G.Adj x u :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hu).1
  have hop {v u : V} (hv : v ∈ Z) (hu : u ∈ c.cutNeighbors x) := opposite_of_zero hx
    (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2.symm hu
  split
  · exact Finset.card_le_one.mpr fun v hv w hw ↦ grid.unique x y v w (hadj hy)
      (fresh_adj (Finset.mem_filter.mp hv).1) (fresh_adj (Finset.mem_filter.mp hw).1)
      (hop hv hy) (hop hw hy)
  · apply Nat.le_zero.mpr
    apply Nat.eq_zero_of_not_pos
    intro hz
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hz
    have h1 : cutDegree c x ≤ 1 := Finset.card_le_one.mpr fun u hu w hw ↦ grid.unique x v u w
      (fresh_adj (Finset.mem_filter.mp hv).1) (hadj hu) (hadj hw)
      (fun q h h' ↦ hop hv hu q h' h) (fun q h h' ↦ hop hv hw q h' h)
    have hc := cutCount_grade (cutDegree_pos hx)
    unfold cutCount at hc
    omega

theorem legs_fit (grid : Grid G) (hx : x ∈ sites c) : fits (grade c x) (legs c x) := by
  refine ⟨zero_count grid hx, ?_⟩
  intro h
  have ht : turns c x := by
    by_contra hn
    unfold grade at h
    split_ifs at h
    contradiction
  obtain ⟨v, hv, hp⟩ := ht
  refine ⟨code c x v, Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
  unfold code
  split
  · omega
  · rw [grade, cutDegree_child hx hv, ite_eq_right (by omega)]
    omega

theorem mem_spectator :
    v ∈ c.spectatorSites x ↔ v ≠ x ∧ v ∈ sites c := by
  simp [Cut.spectatorSites, mem_sites]

theorem remote_data (hv : v ∈ remote c x) :
    v ≠ x ∧ v ∈ sites c ∧ ¬ G.Adj v x := by
  obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hne, hp⟩ := mem_spectator.mp hs
  exact ⟨hne, hp, fun h ↦ hn (Finset.mem_sdiff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr h.symm, c.root_not_removed v (mem_sites.mp hp)⟩)⟩

theorem remote_profile (hv : v ∈ remote c x) (J : Finset V) :
    (c.child x J true).profile v = c.profile v := by
  obtain ⟨hne, _, hnadj⟩ := remote_data hv
  have hj : v ∉ J ∩ c.freshNeighbors x := fun h ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp h).2
  unfold Cut.child Cut.profile
  rw [Cut.cutNeighbors_eraseRoot, Cut.selectedAt_eraseRoot]
  simp [hne, hnadj, hj]

theorem remote_grade (hv : v ∈ remote c x) (J : Finset V) :
    grade (c.child x J true) v = grade c v ∨
      grade c v = 0 ∧ grade (c.child x J true) v = 1 := by
  have htr : turns c v → turns (c.child x J true) v := by
    rintro ⟨u, hu, hp⟩
    obtain ⟨hne, _, hn⟩ := remote_data hv
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hp
    have hux : u ≠ x := fun h ↦ hn (h ▸ fresh_adj hu)
    refine ⟨u, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, ?_⟩,
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩⟩
    exact fun h ↦ (Finset.mem_insert.mp h).elim hux (Finset.mem_sdiff.mp hu).2
  have he : cutDegree (c.child x J true) v = cutDegree c v := by
    rw [cutDegree_eq, remote_profile hv, cutDegree_eq]
  unfold grade
  rw [he]
  by_cases ht : turns c v
  · simp [ht, htr ht]
  · split_ifs <;> simp_all

theorem select_root (hne : c.selected.Nonempty) : ∃ x ∈ sites c, MaxGrade c x := by
  exact Finset.exists_max_image (sites c) (grade c) (hne.image _)

def old (c : Cut G) (q : Finset V) : Finset V := q.filter (· ∈ sites c)

theorem spectator_split (c : Cut G) (x : V) :
    c.spectatorSites x = old c (c.freshNeighbors x) ∪ remote c x := by
  ext v
  by_cases h : v ∈ c.freshNeighbors x
  · simp [remote, old, h, mem_spectator, (fresh_adj h).ne']
  · simp [remote, old, h]

theorem old_disjoint (c : Cut G) (x : V) (q : Finset V) (hq : q ⊆ c.freshNeighbors x) :
    Disjoint (old c q) (remote c x) := by
  exact Finset.disjoint_left.mpr fun _ hu hv ↦ (Finset.mem_sdiff.mp hv).2
    (hq (Finset.mem_filter.mp hu).1)

theorem root_split (hx : x ∈ sites c) :
    sites c = insert x (c.spectatorSites x) := by
  ext y
  by_cases h : y = x
  · simp [h, hx]
  · simp [mem_spectator, h]

theorem sites_iff : v ∈ sites c ↔ ∃ y, (v,y) ∈ c.selected := by
  rw [mem_sites]
  simp [Cut.profile, Finset.card_pos, Finset.Nonempty, Cut.mem_selectedAt]

theorem matrix_sites (hJ : J ⊆ c.freshNeighbors x) :
    sites (c.child x J true) = (old c (c.freshNeighbors x \ J) ∪ J) ∪ remote c x := by
  ext v
  rw [sites_iff, c.child_eq_eraseRoot x J hJ]
  have ha : v ∈ c.freshNeighbors x → v ≠ x := fun h ↦ (fresh_adj h).ne'
  have hb : v ∈ J → v ∈ c.freshNeighbors x := fun h ↦ hJ h
  simp [Cut.eraseRoot, old, remote, mem_spectator, sites_iff]
  grind

theorem scalar_sites (hJ : J ⊆ c.freshNeighbors x) :
    sites (c.child x J false) = J := by
  ext v
  rw [sites_iff, c.child_eq_eraseRoot x J hJ]
  simp [Cut.eraseRoot]

theorem matrix_disjoint (hJ : J ⊆ c.freshNeighbors x) :
    Disjoint (old c (c.freshNeighbors x \ J)) J ∧
      Disjoint (old c (c.freshNeighbors x \ J) ∪ J) (remote c x) := by
  refine ⟨Finset.disjoint_left.mpr fun _ ho ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp ho).1).2,
    Finset.disjoint_union_left.mpr ⟨old_disjoint c x _ Finset.sdiff_subset, ?_⟩⟩
  exact Finset.disjoint_left.mpr fun _ hj hr ↦ (Finset.mem_sdiff.mp hr).2 (hJ hj)

end PEPSProofs.LowCorner

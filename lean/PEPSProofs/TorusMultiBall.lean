import PEPSProofs.TorusGuardBox
import Mathlib.Data.Finset.Sort

/-! Compress the guarded footprint of several torus balls by ranking the
occupied coordinates on each axis. -/

namespace PEPSProofs

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj)

variable {L : ℕ} [NeZero L]

/-- Take every coordinate within the indicated integer offset of one of the
centers, and represent it in the ordinary finite cyclic ordering. -/
def torusAxisFootprint (C : Finset (ZMod L)) (r : ℕ) : Finset (Fin L) :=
  C.biUnion fun v =>
    (Finset.Icc (-(r : ℤ)) (r : ℤ)).image fun z : ℤ => (ZMod.finEquiv L).symm (v + (z : ZMod L))

theorem card_torusAxisFootprint_le (C : Finset (ZMod L)) (r : ℕ) :
    (torusAxisFootprint C r).card ≤ C.card * (2 * r + 1) := by
  apply Finset.card_biUnion_le_card_mul
  intro v _
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem torusAxisFootprint_mono {C : Finset (ZMod L)} {r s : ℕ} (hrs : r ≤ s) :
    torusAxisFootprint C r ⊆ torusAxisFootprint C s := by
  intro a ha
  obtain ⟨v, hv, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩
  simp only [Finset.mem_Icc] at ht ⊢
  omega

theorem add_one_mem_torusAxisFootprint_succ {C : Finset (ZMod L)} {r : ℕ} {a : Fin L}
    (ha : a ∈ torusAxisFootprint C r) : a + 1 ∈ torusAxisFootprint C (r + 1) := by
  obtain ⟨v, hv, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨t + 1, ?_, ?_⟩⟩
  · simp only [Finset.mem_Icc] at ht ⊢
    omega
  · simp only [Int.cast_add, Int.cast_one, add_assoc, map_add, map_one]

theorem sub_one_mem_torusAxisFootprint_succ {C : Finset (ZMod L)} {r : ℕ} {a : Fin L}
    (ha : a ∈ torusAxisFootprint C r) : a - 1 ∈ torusAxisFootprint C (r + 1) := by
  obtain ⟨v, hv, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨t - 1, ?_, ?_⟩⟩
  · simp only [Finset.mem_Icc] at ht ⊢
    omega
  · simp only [Int.cast_sub, Int.cast_one, ← add_sub_assoc, map_sub, map_one]

/-- Rank the retained coordinates in increasing order. -/
noncomputable def cyclicRank (P : Finset (Fin L)) : P ≃o Fin P.card :=
  (P.orderIsoOfFin rfl).symm

omit [NeZero L] in
theorem cyclicRank_val (P : Finset (Fin L)) (a : P) :
    (cyclicRank P a).val = P.sort.idxOf a.1 := Finset.orderIsoOfFin_symm_apply P rfl a

private theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 1 < n) (a : Fin n) :
    (a + 1).val = (a.val + 1) % n := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]

/-- Ranking retains a successor pair of the original cycle, including the
edge from the last coordinate to zero. -/
theorem cyclicRank_add_one (P : Finset (Fin L)) [NeZero P.card]
    (hL : 1 < L) (hP : 1 < P.card) (a b : P) (hab : a.1 + 1 = b.1) :
    cyclicRank P a + 1 = cyclicRank P b := by
  let e := cyclicRank P
  have hb : b.1.val = (a.1.val + 1) % L := by
    rw [← hab, fin_val_add_one hL]
  by_cases hWrap : a.1.val + 1 = L
  · rw [hWrap, Nat.mod_self] at hb
    have haMax (x : P) : x ≤ a := by
      change x.1.val ≤ a.1.val
      have hx := x.1.isLt
      omega
    have hbMin (x : P) : b ≤ x := by
      change b.1.val ≤ x.1.val
      omega
    let last : Fin P.card := ⟨P.card - 1, by omega⟩
    have hlast : last ≤ e a := by simpa only [e.apply_symm_apply] using e.monotone (haMax (e.symm last))
    have hzero : e b ≤ 0 := by
      simpa only [e.apply_symm_apply] using e.monotone (hbMin (e.symm 0))
    have ha : (e a).val + 1 = P.card := by
      change last.val ≤ (e a).val at hlast
      have hx := (e a).isLt
      dsimp only [last] at hlast
      omega
    have hb' : (e b).val = 0 := by
      change (e b).val ≤ (0 : Fin P.card).val at hzero
      simpa only [Fin.val_zero, Nat.le_zero] using hzero
    apply Fin.ext
    change (e a + 1).val = (e b).val
    rw [fin_val_add_one hP, ha, Nat.mod_self, hb']
  · have haB : a.1.val + 1 < L := by
      have ha := a.1.isLt
      omega
    rw [Nat.mod_eq_of_lt haB] at hb
    have hAB : a < b := by
      change a.1.val < b.1.val
      omega
    have heAB : (e a).val < (e b).val := e.strictMono hAB
    have heSucc : (e a).val + 1 = (e b).val := by
      by_contra hn
      have hmid : (e a).val + 1 < (e b).val := by omega
      let i : Fin P.card := ⟨(e a).val + 1, hmid.trans (e b).isLt⟩
      have hx : a < e.symm i := by
        apply e.lt_iff_lt.mp
        rw [e.apply_symm_apply]
        change (e a).val < (e a).val + 1
        omega
      have hy : e.symm i < b := by
        apply e.lt_iff_lt.mp
        rw [e.apply_symm_apply]
        exact hmid
      change a.1.val < (e.symm i).1.val at hx
      change (e.symm i).1.val < b.1.val at hy
      omega
    apply Fin.ext
    change (e a + 1).val = (e b).val
    rw [fin_val_add_one hP, heSucc, Nat.mod_eq_of_lt (e b).isLt]

/-! At a core coordinate both neighbors belong to the guard. Thus ranking
introduces no new adjacency involving a core coordinate. -/

theorem cyclicRank_add_one_iff (P : Finset (Fin L)) [NeZero P.card]
    (hL : 1 < L) (hP : 1 < P.card) (a b : P) (ha : a.1 + 1 ∈ P) :
    a.1 + 1 = b.1 ↔ cyclicRank P a + 1 = cyclicRank P b := by
  refine ⟨cyclicRank_add_one P hL hP a b, fun h => ?_⟩
  let a' : P := ⟨a.1 + 1, ha⟩
  have h' := cyclicRank_add_one P hL hP a a' rfl
  exact congrArg Subtype.val ((cyclicRank P).injective (h'.symm.trans h))

theorem cyclicRank_sub_one_iff (P : Finset (Fin L)) [NeZero P.card]
    (hL : 1 < L) (hP : 1 < P.card) (a b : P) (ha : a.1 - 1 ∈ P) :
    b.1 + 1 = a.1 ↔ cyclicRank P b + 1 = cyclicRank P a := by
  refine ⟨cyclicRank_add_one P hL hP b a, fun h => ?_⟩
  let a' : P := ⟨a.1 - 1, ha⟩
  have ha' : a'.1 + 1 = a.1 := sub_add_cancel _ _
  have h' := cyclicRank_add_one P hL hP a' a ha'
  have hEq : b = a' := (cyclicRank P).injective (add_right_cancel (h.trans h'.symm))
  exact hEq ▸ ha'

theorem three_le_card_torusAxisFootprint_succ (C : Finset (ZMod L)) (hC : C.Nonempty)
    (hL : 3 ≤ L) (r : ℕ) : 3 ≤ (torusAxisFootprint C (r + 1)).card := by
  obtain ⟨v, hv⟩ := hC
  let z (i : Fin 3) : ℤ := (i.val : ℤ) - 1
  let lift (i : Fin 3) : Fin L := (ZMod.finEquiv L).symm (v + (z i : ZMod L))
  have hLift (i : Fin 3) : lift i ∈ torusAxisFootprint C (r + 1) := by
    refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨z i, ?_, rfl⟩⟩
    simp only [Finset.mem_Icc, z]
    have hi := i.isLt
    omega
  have hinj : Function.Injective lift := by
    intro i j h
    have hCast : (z i : ZMod L) = (z j : ZMod L) :=
      add_left_cancel ((ZMod.finEquiv L).symm.injective h)
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (z i) (z j) L).mp hCast
    have hSize : |z j - z i| < (L : ℤ) := by
      rw [abs_lt]
      dsimp [z]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hz := Int.eq_zero_of_abs_lt_dvd hd hSize
    apply Fin.ext
    dsimp [z] at hz
    omega
  have h := Fintype.card_le_of_injective (fun i => (⟨lift i, hLift i⟩ : torusAxisFootprint C (r + 1)))
    (fun i j hij => hinj (congrArg Subtype.val hij))
  simpa using h

/-- The union of graph balls about the prescribed centers. -/
noncomputable def torusMultiBall [Fact (1 < L)] (C : Finset (TorusVertex L L)) (r : ℕ) :
    Finset (TorusVertex L L) :=
  C.biUnion fun v => torusPrefixBall v r

abbrev torusMultiFootprintX (C : Finset (TorusVertex L L)) (r : ℕ) :=
  torusAxisFootprint (C.image Prod.fst) r

abbrev torusMultiFootprintY (C : Finset (TorusVertex L L)) (r : ℕ) :=
  torusAxisFootprint (C.image Prod.snd) r

abbrev torusMultiWidth (C : Finset (TorusVertex L L)) (r : ℕ) :=
  (torusMultiFootprintX C (r + 1)).card

abbrev torusMultiHeight (C : Finset (TorusVertex L L)) (r : ℕ) :=
  (torusMultiFootprintY C (r + 1)).card

theorem torusMultiFootprint_sizes (C : Finset (TorusVertex L L)) (hC : C.Nonempty)
    (hL : 3 ≤ L) (r : ℕ) :
    3 ≤ torusMultiWidth C r ∧ 3 ≤ torusMultiHeight C r ∧
      torusMultiWidth C r ≤ C.card * (2 * r + 3) ∧
      torusMultiHeight C r ≤ C.card * (2 * r + 3) := by
  refine ⟨three_le_card_torusAxisFootprint_succ _ (hC.image _) hL r,
    three_le_card_torusAxisFootprint_succ _ (hC.image _) hL r, ?_, ?_⟩
  · exact (card_torusAxisFootprint_le _ _).trans
      (Nat.mul_le_mul (Finset.card_image_le (s := C) (f := Prod.fst)) (by omega))
  · exact (card_torusAxisFootprint_le _ _).trans
      (Nat.mul_le_mul (Finset.card_image_le (s := C) (f := Prod.snd)) (by omega))

/-- Every active site lies in the unguarded footprint on both axes. -/
theorem torusMultiBall_mem_footprints [Fact (1 < L)] (C : Finset (TorusVertex L L))
    {r : ℕ} {v : TorusVertex L L} (hv : v ∈ torusMultiBall C r) :
    (ZMod.finEquiv L).symm v.1 ∈ torusMultiFootprintX C r ∧
      (ZMod.finEquiv L).symm v.2 ∈ torusMultiFootprintY C r := by
  obtain ⟨root, hroot, hball⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨z, hz, rfl⟩ := torusPrefixBall_fits_offsetBox hball
  exact ⟨Finset.mem_biUnion.mpr ⟨root.1, Finset.mem_image_of_mem _ hroot,
    Finset.mem_image.mpr ⟨z.1, Finset.mem_Icc.mpr (abs_le.mp hz.1), rfl⟩⟩,
    Finset.mem_biUnion.mpr ⟨root.2, Finset.mem_image_of_mem _ hroot,
      Finset.mem_image.mpr ⟨z.2, Finset.mem_Icc.mpr (abs_le.mp hz.2), rfl⟩⟩⟩

/-- The product of the two guarded coordinate footprints. -/
def torusMultiGuard (C : Finset (TorusVertex L L)) (r : ℕ) : Set (TorusVertex L L) :=
  {v | (ZMod.finEquiv L).symm v.1 ∈ torusMultiFootprintX C (r + 1) ∧
      (ZMod.finEquiv L).symm v.2 ∈ torusMultiFootprintY C (r + 1)}

theorem torusMultiBall_subset_guard [Fact (1 < L)] (C : Finset (TorusVertex L L)) (r : ℕ)
    {v : TorusVertex L L} (hv : v ∈ torusMultiBall C r) : v ∈ torusMultiGuard C r :=
  let h := torusMultiBall_mem_footprints C hv
  ⟨torusAxisFootprint_mono (Nat.le_succ _) h.1, torusAxisFootprint_mono (Nat.le_succ _) h.2⟩

theorem torusMultiBall_neighbor_mem_guard [Fact (1 < L)] (C : Finset (TorusVertex L L))
    {r : ℕ} {v w : TorusVertex L L} (hv : v ∈ torusMultiBall C r)
    (hAdj : (torusGraph L L).Adj v w) : w ∈ torusMultiGuard C r := by
  obtain ⟨hx, hy⟩ := torusMultiBall_mem_footprints C hv
  have hvG := torusMultiBall_subset_guard C r hv
  rw [torusGraph_adj] at hAdj
  rcases hAdj with ⟨hey, hex | hex⟩ | ⟨hex, hey | hey⟩
  · exact ⟨by
      simpa only [← map_one (ZMod.finEquiv L).symm, ← map_add, hex] using
        add_one_mem_torusAxisFootprint_succ hx, hey ▸ hvG.2⟩
  · have hex' : v.1 - 1 = w.1 := sub_eq_iff_eq_add.mpr hex.symm
    exact ⟨by
      simpa only [← map_one (ZMod.finEquiv L).symm, ← map_sub, hex'] using
        sub_one_mem_torusAxisFootprint_succ hx, hey ▸ hvG.2⟩
  · exact ⟨hex ▸ hvG.1, by
      simpa only [← map_one (ZMod.finEquiv L).symm, ← map_add, hey] using
        add_one_mem_torusAxisFootprint_succ hy⟩
  · have hey' : v.2 - 1 = w.2 := sub_eq_iff_eq_add.mpr hey.symm
    exact ⟨hex ▸ hvG.1, by
      simpa only [← map_one (ZMod.finEquiv L).symm, ← map_sub, hey'] using
        sub_one_mem_torusAxisFootprint_succ hy⟩

private noncomputable def rankedAxis (P : Finset (Fin L)) [NeZero P.card] : P ≃ ZMod P.card :=
  (cyclicRank P).toEquiv.trans (ZMod.finEquiv P.card).toEquiv

private theorem finEquiv_add_one_iff {n : ℕ} [NeZero n] (a b : Fin n) :
    ZMod.finEquiv n a + 1 = ZMod.finEquiv n b ↔ a + 1 = b := by
  rw [← map_one (ZMod.finEquiv n), ← map_add, EquivLike.apply_eq_iff_eq]

private theorem rankedAxis_adj_iff (P : Finset (Fin L)) [NeZero P.card]
    (hL : 1 < L) (hP : 1 < P.card) (a b : P) (haPlus : a.1 + 1 ∈ P) (haMinus : a.1 - 1 ∈ P) :
    (ZMod.finEquiv L a.1 + 1 = ZMod.finEquiv L b.1 ∨
      ZMod.finEquiv L b.1 + 1 = ZMod.finEquiv L a.1) ↔
      ((rankedAxis P a) + 1 = rankedAxis P b ∨ (rankedAxis P b) + 1 = rankedAxis P a) := by
  change (_ ∨ _) ↔
    (ZMod.finEquiv P.card (cyclicRank P a) + 1 = ZMod.finEquiv P.card (cyclicRank P b) ∨
      ZMod.finEquiv P.card (cyclicRank P b) + 1 = ZMod.finEquiv P.card (cyclicRank P a))
  simp only [finEquiv_add_one_iff]
  exact or_congr (cyclicRank_add_one_iff P hL hP a b haPlus) (cyclicRank_sub_one_iff P hL hP a b haMinus)

private def torusMultiGuardCoordinates (C : Finset (TorusVertex L L)) (r : ℕ) :
    torusMultiGuard C r ≃ torusMultiFootprintX C (r + 1) × torusMultiFootprintY C (r + 1) where
  toFun v := (⟨(ZMod.finEquiv L).symm v.1.1, v.2.1⟩, ⟨(ZMod.finEquiv L).symm v.1.2, v.2.2⟩)
  invFun a := ⟨(ZMod.finEquiv L a.1.1, ZMod.finEquiv L a.2.1), by
    change (ZMod.finEquiv L).symm (ZMod.finEquiv L a.1.1) ∈ _ ∧
      (ZMod.finEquiv L).symm (ZMod.finEquiv L a.2.1) ∈ _
    simp only [RingEquiv.symm_apply_apply]
    exact ⟨a.1.2, a.2.2⟩⟩
  left_inv v := Subtype.ext (Prod.ext
    ((ZMod.finEquiv L).apply_symm_apply v.1.1) ((ZMod.finEquiv L).apply_symm_apply v.1.2))
  right_inv a := Prod.ext (Subtype.ext ((ZMod.finEquiv L).symm_apply_apply a.1.1))
    (Subtype.ext ((ZMod.finEquiv L).symm_apply_apply a.2.1))

section GuardTransport

variable (C : Finset (TorusVertex L L)) (r : ℕ)
variable [NeZero (torusMultiWidth C r)] [NeZero (torusMultiHeight C r)]

/-- The compressed rectangle is exactly the product of the occupied ranks on
both guarded axes. -/
noncomputable def torusMultiGuardEquiv :
    torusMultiGuard C r ≃ TorusVertex (torusMultiWidth C r) (torusMultiHeight C r) :=
  (torusMultiGuardCoordinates C r).trans (Equiv.prodCongr (rankedAxis _) (rankedAxis _))

variable [Fact (1 < L)] [Fact (1 < torusMultiWidth C r)] [Fact (1 < torusMultiHeight C r)]

private theorem torusMultiGuardEquiv_adj_iff_core (a b : torusMultiGuard C r)
    (ha : a.1 ∈ torusMultiBall C r) :
    (torusGraph L L).Adj a.1 b.1 ↔
      (torusGraph (torusMultiWidth C r) (torusMultiHeight C r)).Adj
        (torusMultiGuardEquiv C r a) (torusMultiGuardEquiv C r b) := by
  let ax := (torusMultiGuardCoordinates C r a).1
  let ay := (torusMultiGuardCoordinates C r a).2
  let bx := (torusMultiGuardCoordinates C r b).1
  let by' := (torusMultiGuardCoordinates C r b).2
  obtain ⟨hx, hy⟩ := torusMultiBall_mem_footprints C ha
  have hX := rankedAxis_adj_iff _ (Fact.out : 1 < L) (Fact.out : 1 < torusMultiWidth C r) ax bx
    (add_one_mem_torusAxisFootprint_succ hx) (sub_one_mem_torusAxisFootprint_succ hx)
  have hY := rankedAxis_adj_iff _ (Fact.out : 1 < L) (Fact.out : 1 < torusMultiHeight C r) ay by'
    (add_one_mem_torusAxisFootprint_succ hy) (sub_one_mem_torusAxisFootprint_succ hy)
  have ax' : ZMod.finEquiv L ax.1 = a.1.1 := (ZMod.finEquiv L).apply_symm_apply a.1.1
  have ay' : ZMod.finEquiv L ay.1 = a.1.2 := (ZMod.finEquiv L).apply_symm_apply a.1.2
  have bx' : ZMod.finEquiv L bx.1 = b.1.1 := (ZMod.finEquiv L).apply_symm_apply b.1.1
  have by'' : ZMod.finEquiv L by'.1 = b.1.2 := (ZMod.finEquiv L).apply_symm_apply b.1.2
  rw [ax', bx'] at hX
  rw [ay', by''] at hY
  have heX : a.1.1 = b.1.1 ↔ rankedAxis _ ax = rankedAxis _ bx := by
    rw [← ax', ← bx', EquivLike.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
  have heY : a.1.2 = b.1.2 ↔ rankedAxis _ ay = rankedAxis _ by' := by
    rw [← ay', ← by'', EquivLike.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
  rw [torusGraph_adj, torusGraph_adj]
  exact or_congr (and_congr heY hX) (and_congr heX hY)

/-- Transfer the active sites themselves, by the same deterministic ranking
used for their surrounding guard. -/
noncomputable def torusMultiSupport (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusMultiBall C r) : Finset (TorusVertex (torusMultiWidth C r) (torusMultiHeight C r)) :=
  U.attach.image fun u => torusMultiGuardEquiv C r ⟨u.1, torusMultiBall_subset_guard C r (hU u.2)⟩

omit [Fact (1 < torusMultiWidth C r)] [Fact (1 < torusMultiHeight C r)] in
private theorem torusMultiSupport_active_iff (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusMultiBall C r) (v : torusMultiGuard C r) :
    v.1 ∈ U ↔ torusMultiGuardEquiv C r v ∈ torusMultiSupport C r U hU := by
  constructor
  · intro hv
    exact Finset.mem_image.mpr ⟨⟨v.1, hv⟩, Finset.mem_attach _ _, rfl⟩
  · intro hv
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp hv
    have hId : (⟨u.1, torusMultiBall_subset_guard C r (hU u.2)⟩ : torusMultiGuard C r) = v :=
      (torusMultiGuardEquiv C r).injective he
    exact congrArg Subtype.val hId ▸ u.2

/-- The guarded footprints preserve every bond touching an active site.
Compressed neighbors on the guard alone carry no constraints. -/
noncomputable def torusMultiSupportIso (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusMultiBall C r) :
    SupportIncidenceIso (torusGraph L L) U (torusGraph (torusMultiWidth C r) (torusMultiHeight C r))
      (torusMultiSupport C r U hU) := by
  let g : GuardedSupportTransport (torusGraph L L) U
      (torusGraph (torusMultiWidth C r) (torusMultiHeight C r)) (torusMultiSupport C r U hU)
      (torusMultiGuard C r) Set.univ :=
    { vertices := (torusMultiGuardEquiv C r).trans (Equiv.Set.univ _).symm
      source_active := fun _ hv => torusMultiBall_subset_guard C r (hU hv)
      target_active := fun _ _ => Set.mem_univ _
      source_edges := fun e => e.2.elim
        (fun hv => ⟨torusMultiBall_subset_guard C r (hU hv),
          torusMultiBall_neighbor_mem_guard C (hU hv) e.1.2.2⟩)
        (fun hv => ⟨torusMultiBall_neighbor_mem_guard C (hU hv) e.1.2.2.symm,
          torusMultiBall_subset_guard C r (hU hv)⟩)
      target_edges := fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
      active_iff := torusMultiSupport_active_iff C r U hU
      adjacency_iff := fun a b h => by
        rcases h with ha | hb
        · exact torusMultiGuardEquiv_adj_iff_core C r a b (hU ha)
        · exact ((torusGraph L L).adj_comm a.1 b.1).trans
            ((torusMultiGuardEquiv_adj_iff_core C r b a (hU hb)).trans
              ((torusGraph (torusMultiWidth C r) (torusMultiHeight C r)).adj_comm _ _)) }
  exact g.toSupportIncidenceIso

/-- The normalized contraction on any active subset of the union of the balls
is exactly the contraction of its transported rows in the compressed rectangle. -/
theorem partialContraction_eq_multiBall_torus {D p : ℕ} (hD : D ≠ 0)
    (A : SiteRows (torusGraph L L) D p) (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall C r) :
    partialContraction A U =
      partialContraction ((torusMultiSupportIso C r U hU).transportRows A)
        (torusMultiSupport C r U hU) :=
  partialContraction_transportRows (torusMultiSupportIso C r U hU) A hD

end GuardTransport

end PEPSProofs

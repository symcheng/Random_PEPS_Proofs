import PEPSProofs.CheckerboardWhiteGenerationFourGeometry
import PEPSProofs.TorusGuardBox
import Mathlib.Combinatorics.Colex

/-! A four-white component can be anchored across the torus seam. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open scoped BigOperators

private theorem whiteFour_ring_box (i : Fin 8) : inOffsetBox 2 (whiteFourKingOffset i) := by
  fin_cases i <;> unfold inOffsetBox <;> decide +kernel

private theorem whiteFour_box_mono {r s : ℕ} {p : ℤ × ℤ} (h : r ≤ s) (hp : inOffsetBox r p) :
    inOffsetBox s p := by
  have hs : (r : ℤ) ≤ s := by exact_mod_cast h
  exact ⟨hp.1.trans hs, hp.2.trans hs⟩

private theorem whiteFour_box_add {r s : ℕ} {p q : ℤ × ℤ}
    (hp : inOffsetBox r p) (hq : inOffsetBox s q) : inOffsetBox (r+s) (p+q) := by
  exact ⟨by simpa using (abs_add_le p.1 q.1).trans (add_le_add hp.1 hq.1),
    by simpa using (abs_add_le p.2 q.2).trans (add_le_add hp.2 hq.2)⟩

private theorem whiteFour_torusOffset_zero {L : ℕ} (a : ZMod L × ZMod L) :
    torusOffset a 0 = a := by
  apply Prod.ext <;> simp [torusOffset]

private theorem whiteFour_torusOffset_add {L : ℕ} (a : ZMod L × ZMod L) (p q : ℤ × ℤ) :
    torusOffset (torusOffset a p) q = torusOffset a (p+q) := by
  apply Prod.ext <;> simp [torusOffset, Int.cast_add, add_assoc]

/-- The king-neighbour directions at a torus endpoint. -/
def whiteFourTorusDirections {L : ℕ} (pts : Finset (ZMod L × ZMod L)) (a : ZMod L × ZMod L) :
    Finset (Fin 8) :=
  Finset.univ.filter fun i ↦ torusOffset a (whiteFourKingOffset i) ∈ pts

/-- The king mask of a torus endpoint in the paper's fine coordinates. -/
def whiteFourTorusMaskAt {L : ℕ} (pts : Finset (ZMod L × ZMod L)) (a : ZMod L × ZMod L) : ℕ :=
  ∑ i ∈ whiteFourTorusDirections pts a, 2 ^ i.val

/-- A king mask can be computed before projecting a small configuration
to the torus. This applies to both three- and four-endpoint selections. -/
theorem whiteFour_torus_mask_lift {L : ℕ} (hL : 12 < L) (root : ZMod L × ZMod L)
    (pts : Finset (ℤ × ℤ)) (hPts : ∀ p ∈ pts, inOffsetBox 4 p) (p : ℤ × ℤ) (hp : p ∈ pts) :
    whiteFourTorusMaskAt (pts.image (torusOffset root)) (torusOffset root p) = whiteFourMaskAt pts p := by
  unfold whiteFourTorusMaskAt whiteFourMaskAt
  congr 1
  ext i
  simp only [whiteFourTorusDirections, whiteFourNeighbourDirections, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, whiteFour_torusOffset_add]
  constructor
  · rintro ⟨x,hx,hEq⟩
    have hX : inOffsetBox 6 x := whiteFour_box_mono (by decide) (hPts x hx)
    have hP : inOffsetBox 6 (p + whiteFourKingOffset i) := whiteFour_box_add (hPts p hp) (whiteFour_ring_box i)
    rwa [← torusOffset_inj_of_inBox hL root hX hP hEq]
  · exact fun h ↦ ⟨_,h,rfl⟩

/-- The fourth-row planar anchor selection also holds on every even torus
within the size range of the manuscript. -/
theorem whiteFour_choose_torus_anchor {L : ℕ} (hL : 12 < L)
    (pts : Finset (ZMod L × ZMod L)) (hCard : pts.card = 4) :
    ∃ a ∈ pts, whiteFourTorusMaskAt pts a ∈ whiteFourMasks := by
  by_contra! hNone
  have hDense (a : ZMod L × ZMod L) (ha : a ∈ pts) : 1 < (whiteFourTorusDirections pts a).card := by
    by_contra! h
    exact hNone a ha (whiteFour_sparse_mask _ h)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < pts.card)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (hDense a ha)
  let p := torusOffset a (whiteFourKingOffset i)
  let q := torusOffset a (whiteFourKingOffset j)
  have hp : p ∈ pts := (Finset.mem_filter.mp hi).2
  have hq : q ∈ pts := (Finset.mem_filter.mp hj).2
  have hZeroBox : inOffsetBox 2 (0 : ℤ × ℤ) := by unfold inOffsetBox; decide +kernel
  have hinj (root : ZMod L × ZMod L) {x y : ℤ × ℤ} (hx : inOffsetBox 2 x) (hy : inOffsetBox 2 y)
      (he : torusOffset root x = torusOffset root y) : x = y := torusOffset_inj_of_inBox (by omega) root hx hy he
  have hpa : p ≠ a := by
    intro h
    exact whiteFourOffset_ne_zero i (hinj a (whiteFour_ring_box i) hZeroBox
      (h.trans (whiteFour_torusOffset_zero a).symm))
  have hqa : q ≠ a := by
    intro h
    exact whiteFourOffset_ne_zero j (hinj a (whiteFour_ring_box j) hZeroBox
      (h.trans (whiteFour_torusOffset_zero a).symm))
  have hpq : p ≠ q := fun h ↦ hij (whiteFourOffset_injective (hinj a (whiteFour_ring_box i) (whiteFour_ring_box j) h))
  let prior : Finset (ZMod L × ZMod L) := {a,p,q}
  have hPriorCard : prior.card = 3 := by
    have h : a ∉ ({p,q} : Finset (ZMod L × ZMod L)) := by simp [Ne.symm hpa, Ne.symm hqa]
    show (insert a ({p,q} : Finset (ZMod L × ZMod L))).card = 3
    rw [Finset.card_insert_of_notMem h, Finset.card_pair hpq]
  obtain ⟨r,hr,hrDistinct⟩ := Finset.exists_mem_notMem_of_card_lt_card (show prior.card < pts.card by omega)
  have hAll : insert r prior = pts := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [prior, Finset.insert_subset_iff, ha, hp, hq] using hr
    · rw [Finset.card_insert_of_notMem hrDistinct, hPriorCard, hCard]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by have := hDense r hr; omega :
    0 < (whiteFourTorusDirections pts r).card)
  let w := torusOffset r (whiteFourKingOffset k)
  have hw : w ∈ pts := (Finset.mem_filter.mp hk).2
  have hwr : w ≠ r := by
    intro h
    exact whiteFourOffset_ne_zero k (hinj r (whiteFour_ring_box k) hZeroBox
      (h.trans (whiteFour_torusOffset_zero r).symm))
  have hwPrior : w ∈ prior := by
    rw [← hAll, Finset.mem_insert] at hw
    exact hw.resolve_left hwr
  obtain ⟨base,hBase,hOrigin⟩ : ∃ base ∈ ({0,whiteFourKingOffset i,whiteFourKingOffset j} : Finset (ℤ × ℤ)),
      torusOffset a base = w := by
    simp only [prior, Finset.mem_insert, Finset.mem_singleton] at hwPrior
    rcases hwPrior with h | h | h
    · exact ⟨0,by simp,(whiteFour_torusOffset_zero a).trans h.symm⟩
    · exact ⟨whiteFourKingOffset i,by simp,h.symm⟩
    · exact ⟨whiteFourKingOffset j,by simp,h.symm⟩
  have hBaseBox : inOffsetBox 2 base := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBase
    rcases hBase with rfl | rfl | rfl
    · exact hZeroBox
    · exact whiteFour_ring_box i
    · exact whiteFour_ring_box j
  obtain ⟨k', hk'⟩ := whiteFourOffset_neg k
  have hrLift : torusOffset a (base + whiteFourKingOffset k') = r := by
    rw [← whiteFour_torusOffset_add, hOrigin, show w = torusOffset r (whiteFourKingOffset k) from rfl]
    rw [whiteFour_torusOffset_add, hk', add_neg_cancel, whiteFour_torusOffset_zero]
  let planar : Finset (ℤ × ℤ) :=
    {base + whiteFourKingOffset k', 0, whiteFourKingOffset i, whiteFourKingOffset j}
  have hPlanarBox (x : ℤ × ℤ) (hx : x ∈ planar) : inOffsetBox 4 x := by
    simp only [planar, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact whiteFour_box_add hBaseBox (whiteFour_ring_box k')
    · exact whiteFour_box_mono (by decide) hZeroBox
    · exact whiteFour_box_mono (by decide) (whiteFour_ring_box i)
    · exact whiteFour_box_mono (by decide) (whiteFour_ring_box j)
  have hLift : planar.image (torusOffset a) = pts := by
    rw [← hAll]
    simp only [planar, Finset.image_insert, Finset.image_singleton, hrLift, whiteFour_torusOffset_zero]
    rfl
  have hPlanCard : planar.card = 4 := by
    have hEq := Finset.card_image_of_injOn (s := planar) (f := torusOffset a)
      (fun x hx y hy he ↦ torusOffset_inj_of_inBox (by omega : 2 * 4 < L) a
        (hPlanarBox x hx) (hPlanarBox y hy) he)
    rwa [hLift, hCard, eq_comm] at hEq
  obtain ⟨x,hx,hGood⟩ := whiteFour_choose_planar_anchor planar hPlanCard
  apply hNone (torusOffset a x)
  · rw [← hLift]
    exact Finset.mem_image_of_mem _ hx
  · rw [← hLift, whiteFour_torus_mask_lift hL a planar hPlanarBox x hx]
    exact hGood

/-- A direction bit is set exactly when its index was included in the mask. -/
theorem whiteFour_testBit_mask (directions : Finset (Fin 8)) (i : Fin 8) :
    (∑ j ∈ directions, (2 : ℕ) ^ j.val).testBit i.val = true ↔ i ∈ directions := by
  have hSum : ∑ j ∈ directions, (2 : ℕ) ^ j.val =
      ∑ j ∈ directions.image Fin.val, (2 : ℕ) ^ j := by
    symm
    exact Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, hSum, Finset.toFinset_bitIndices_sum_two_pow]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,hEq⟩
    exact (Fin.ext hEq : j = i) ▸ hj
  · exact fun hi ↦ ⟨i,hi,rfl⟩

private theorem whiteFour_outer_directions (c : Fin 8) :
    ((generationOuterPositions c).all fun p ↦ (List.finRange 8).any
      fun i ↦ whiteFourKingOffset i == p) = true := by
  fin_cases c <;> decide +kernel

private theorem whiteFour_visible_test {L : ℕ} (pts : Finset (ZMod L × ZMod L)) (a : ZMod L × ZMod L)
    (c : Fin 8) (p : ℤ × ℤ) (hp : p ∈ generationOuterPositions c) :
    ((List.finRange 8).any fun i ↦ (whiteFourKingOffset i == p) &&
      (whiteFourTorusMaskAt pts a).testBit i.val) = true ↔ torusOffset a p ∈ pts := by
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i,rfl,hi⟩
    exact (Finset.mem_filter.mp ((whiteFour_testBit_mask _ _).mp hi)).2
  · intro ht
    have h := List.all_eq_true.mp (whiteFour_outer_directions c) p hp
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    have he : whiteFourKingOffset i = p := beq_iff_eq.mp hi
    refine ⟨i, he, (whiteFour_testBit_mask _ _).mpr ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ ht⟩

/-- The selected outer flags are the restriction of the full torus king mask. -/
theorem whiteFour_flags_project {L : ℕ} (pts : Finset (ZMod L × ZMod L)) (a : ZMod L × ZMod L)
    (c : Fin 8) (flags : List ℕ) (hLength : flags.length = (generationOuterPositions c).length)
    (hSelected : ∀ pf ∈ (generationOuterPositions c).zip flags, pf.2 = 1 ↔ torusOffset a pf.1 ∈ pts) :
    flags.map (· == 1) = whiteFourVisible c (whiteFourTorusMaskAt pts a) := by
  unfold whiteFourVisible
  conv_lhs => rw [← List.map_snd_zip hLength.le]
  conv_rhs => rw [← List.map_fst_zip hLength.ge]
  simp only [List.map_map]
  apply List.map_congr_left
  rintro ⟨p,f⟩ hf
  apply Bool.eq_iff_iff.mpr
  exact (beq_iff_eq.trans (hSelected (p,f) hf)).trans ((whiteFour_visible_test pts a c p (List.of_mem_zip hf).1).symm)

end PEPSProofs.CheckerboardWhiteGeneration

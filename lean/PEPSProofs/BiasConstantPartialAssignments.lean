import PEPSProofs.BiasConstantPartialSpin
import Mathlib.Data.List.Nodup

/-! Independent enumeration of joint ket and bra bit assignments for a
marked bond. The unmarked assignment is the all-zero pair. -/

namespace PEPSProofs.BiasConstant.PartialSpin

set_option maxRecDepth 12000

/-- Each selected ket sends a bit to its matching bra. A missing arrow
makes the choice invalid, recorded by a fifth bit. -/
private def send (u i target : ℕ) : ℕ :=
  if u.testBit i then if target = 0 then 16 else 1 <<< (target - 1) else 0

def imageBits (s : Site) (u : ℕ) : ℕ :=
  digits (fun a b c d ↦
    send u 0 a ||| send u 1 b ||| send u 2 c ||| send u 3 d) s.code

/-- The pairs (ket, bra) allowed by one partial bijection. -/
def assignments (s : Site) : List (ℕ × ℕ) :=
  ((List.range 15).map fun i ↦ (i + 1, imageBits s (i + 1))).filter fun z ↦ z.2 < 16

def common (x y : Site) : ℕ :=
  ((assignments x).filter fun p ↦ (assignments y).contains p).length

theorem mem_assignments (s : Site) (u v : ℕ) :
    (u, v) ∈ assignments s ↔ 1 ≤ u ∧ u ≤ 15 ∧ v = imageBits s u ∧ v < 16 := by
  simp only [assignments, List.mem_filter, List.mem_map, List.mem_range, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl, rfl⟩, h⟩
    exact ⟨by omega, by omega, rfl, h⟩
  · rintro ⟨hu, hu', rfl, h⟩
    refine ⟨⟨u - 1, by omega, by omega, ?_⟩, h⟩
    rw [Nat.sub_add_cancel hu]

theorem assignments_nodup (s : Site) : (assignments s).Nodup := by
  unfold assignments
  refine List.Nodup.filter _ (List.Nodup.map ?_ List.nodup_range)
  intro i j h
  exact Nat.add_right_cancel (Prod.mk.inj h).1

private def matchesRow (x : Site) : Bool :=
  sites.all fun y ↦ decide (overlap x.bits y.bits = common x y)

private def block (n : ℕ) : Bool :=
  ((sites.drop (14 * n)).take 14).all matchesRow

set_option maxHeartbeats 2000000

private theorem block0 : block 0 = true := by
  decide +kernel

private theorem block1 : block 1 = true := by
  decide +kernel

private theorem block2 : block 2 = true := by
  decide +kernel

private theorem block3 : block 3 = true := by
  decide +kernel

private theorem block4 : block 4 = true := by
  decide +kernel

private theorem block5 : block 5 = true := by
  decide +kernel

private theorem block6 : block 6 = true := by
  decide +kernel

private theorem block7 : block 7 = true := by
  decide +kernel

private theorem block8 : block 8 = true := by
  decide +kernel

private theorem block9 : block 9 = true := by
  decide +kernel

private theorem block10 : block 10 = true := by
  decide +kernel

private theorem block11 : block 11 = true := by
  decide +kernel

private theorem block12 : block 12 = true := by
  decide +kernel

private theorem block13 : block 13 = true := by
  decide +kernel

private theorem prepend {n : ℕ} (ha : block n = true)
    (hb : (sites.drop (14 * (n + 1))).all matchesRow = true) :
    (sites.drop (14 * n)).all matchesRow = true := by
  let xs := sites.drop (14 * n)
  have he : (xs.drop 14).all matchesRow = true := by
    simpa only [xs, List.drop_drop, Nat.mul_add, Nat.mul_one] using hb
  change xs.all matchesRow = true
  rw [← List.take_append_drop 14 xs, List.all_append, he, Bool.and_true]
  exact ha

/-- Every packed count agrees with the intersection of the two lists of
nonzero assignments. The fourteen blocks cover the first 196 rows. -/
theorem checked_common {x y : Site} (hx : x ∈ sites) (hy : y ∈ sites) :
    overlap x.bits y.bits = common x y := by
  have last : (sites.drop (14 * 14)).all matchesRow = true := by
    rw [List.drop_eq_nil_of_le (show sites.length ≤ 14 * 14 by rw [sites_length]; decide)]
    rfl
  have h : sites.all matchesRow = true := by
    change (sites.drop (14 * 0)).all matchesRow = true
    apply prepend block0
    apply prepend block1
    apply prepend block2
    apply prepend block3
    apply prepend block4
    apply prepend block5
    apply prepend block6
    apply prepend block7
    apply prepend block8
    apply prepend block9
    apply prepend block10
    apply prepend block11
    apply prepend block12
    apply prepend block13
    exact last
  have row := List.all_eq_true.mp h x hx
  exact of_decide_eq_true (List.all_eq_true.mp row y hy)

/-- The identity digit tuple (1,2,3,4) identifies the ket and bra
physical indices of each replica. -/
theorem identity_mem : site 194 ∈ sites := by
  refine List.mem_map.mpr ⟨194, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide +kernel⟩

theorem sites_nodup : sites.Nodup := by
  refine List.Nodup.map ?_ (List.Nodup.filter _ List.nodup_range)
  intro a b h
  exact congrArg Site.code h

end PEPSProofs.BiasConstant.PartialSpin

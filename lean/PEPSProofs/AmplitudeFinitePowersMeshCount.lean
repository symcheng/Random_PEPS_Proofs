import PEPSProofs.AmplitudeFinitePowersMesh
import PEPSProofs.AmplitudeFinitePowersBallExterior

/-! Size of the deleted grid in a square, with a pinned corner for either domain. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S : Finset (TorusVertex L L)} {o v w : TorusVertex L L} {k m : ℕ}

def FitsSquare (o : TV) (m : ℕ) (S : Finset TV) : Prop :=
  ∀ v ∈ S, (loc o v).1 < m ∧ (loc o v).2 < m

theorem multiples_count (hk : k ≤ m) :
    (Finset.filter (fun i ↦ i % k = 0) (Finset.range m)).card * k ≤ 2 * m := by
  let T := (Finset.range (m / k + 1)).image (fun i ↦ i * k)
  have hs : (Finset.range m).filter (fun i ↦ i % k = 0) ⊆ T := by
    intro i hi
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_image.mpr ⟨i / k, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp ht).le)
    · simpa only [he, add_zero] using Nat.div_add_mod' i k
  refine (Nat.mul_le_mul_right k ((Finset.card_le_card hs).trans Finset.card_image_le)).trans ?_
  rw [Finset.card_range, Nat.add_mul, one_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) hk

omit [Fact (1 < L)] in
theorem mesh_cost (hk : k ≤ m) (hf : FitsSquare o m S) :
    (S \ retained o k S).card * k ≤ 4 * m ^ 2 := by
  let R := Finset.range m
  let I := R.filter fun i ↦ i % k = 0
  have hs : (S \ retained o k S).image (loc o) ⊆ (I ×ˢ R) ∪ (R ×ˢ I) := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hv
    have hx := Finset.mem_range.mpr (hf v ha).1
    have hy := Finset.mem_range.mpr (hf v ha).2
    have he : onMesh o k v := by
      by_contra hn
      exact hb (Finset.mem_filter.mpr ⟨ha, hn⟩)
    rcases he with hl | hl
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hl⟩, hy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hy, hl⟩⟩)
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ (loc_injective o), Finset.card_product, Finset.card_product,
    show R.card = m from Finset.card_range _] at ht
  refine (Nat.mul_le_mul_right k ht).trans ?_
  have hc : I.card * k ≤ 2 * m := multiples_count hk
  calc
    _ = 2 * m * (I.card * k) := by ring
    _ ≤ 2 * m * (2 * m) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

omit [NeZero L] [Fact (1 < L)] in
theorem rank_shift (x : ZMod L) {a : ℤ} {r : ℕ} (ha : a.natAbs ≤ r) (hl : 2 * r < L) :
    rankFrom (x - (r : ZMod L)) (x + (a : ZMod L)) ≤ 2 * r := by
  have he : x + a - (x - r) = (((a + r).toNat : ℕ) : ZMod L) := by
    rw [← Int.cast_natCast (R := ZMod L) (a + r).toNat,
      Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
    abel
  unfold rankFrom
  rw [he, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem ball_square (v : TV) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < L) :
    ∃ o : TV, o ∉ torusPrefixBall v r ∧ FitsSquare o (2 * r + 1) (torusPrefixBall v r) := by
  let o := torusOffset v (-(r : ℤ), -(r : ℤ))
  refine ⟨o, ?_, ?_⟩
  · intro ho
    obtain ⟨a, b, hab, he⟩ := mem_torusPrefixBall_integer_displacement ho
    have hi := torusOffset_inj_of_inBox (r := r) (by omega) v
      (z := (-(r : ℤ), -(r : ℤ))) (w := (a, b)) (by simp [inOffsetBox])
      (by simp only [inOffsetBox, abs_le]; omega) he
    simp only [Prod.mk.injEq] at hi
    omega
  · intro y hy
    obtain ⟨a, b, hab, rfl⟩ := mem_torusPrefixBall_integer_displacement hy
    simp only [o, loc, torusOffset, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
    exact ⟨Nat.lt_succ_of_le (rank_shift _ (by omega) (by omega)),
      Nat.lt_succ_of_le (rank_shift _ (by omega) (by omega))⟩

theorem Domain.enclosing_square (t : Domain L) {D : ℕ} (hd : 0 < D)
    (hn : t.size ≤ 4 * D ^ 6) :
    ∃ o : TV, o ∉ t.active ∧ FitsSquare o (6 * D ^ 3) t.active := by
  have hp : 0 < D ^ 3 := pow_pos hd 3
  rw [show D ^ 6 = (D ^ 3) ^ 2 by ring] at hn
  cases t with
  | holes v w hL hne hsep =>
    have hl : L ≤ 6 * D ^ 3 := by
      simp only [Domain.size] at hn
      have hs : L ^ 2 ≤ 4 * (D ^ 3) ^ 2 + 2 := by omega
      by_contra! hh
      nlinarith [Nat.pow_le_pow_left hh.le 2]
    refine ⟨v, by simp [Domain.active, surviving], fun x _ ↦ ?_⟩
    exact ⟨(ZMod.val_lt _).trans_le hl, (ZMod.val_lt _).trans_le hl⟩
  | last r hr hfit =>
    have hm : 2 * r + 1 ≤ 6 * D ^ 3 := by
      simp only [Domain.size] at hn
      by_contra! hh
      have hh' : 2 * D ^ 3 ≤ r := by omega
      nlinarith [Nat.pow_le_pow_left hh' 2]
    obtain ⟨o, ho, hf⟩ := ball_square (lastSite L) hr hfit
    rw [Domain.active, last_local_prefix]
    refine ⟨o, fun h ↦ ho (Finset.mem_erase.mp h).2, fun x hx ↦ ?_⟩
    obtain ⟨ha, hb⟩ := hf x (Finset.mem_erase.mp hx).2
    exact ⟨ha.trans_le hm, hb.trans_le hm⟩

end PEPSProofs.AmplitudeFinitePowers

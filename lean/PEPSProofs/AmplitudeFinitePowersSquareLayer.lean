import PEPSProofs.AmplitudeFinitePowersMesh
import Mathlib.Data.Nat.Dist
import PEPSProofs.AmplitudeFinitePowersLocality

/-! Connected square layers in a translated torus chart. The outer radius is below half the side length. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {v w o : TorusVertex L L} {r k : ℕ}
variable {O S B T : Finset (TorusVertex L L)}

def height (k i j : ℕ) := max (Nat.dist i k) (Nat.dist j k)

def level (o : TV) (k : ℕ) (v : TV) := height k (loc o v).1 (loc o v).2

def corner (k : ℕ) (v : TV) : TV := (v.1 - k, v.2 - k)

omit [NeZero L] [Fact (1 < L)] in
theorem level_origin (hk : 2 * k < L) (v : TV) : level (corner k v) k v = 0 := by
  have hk' : k < L := by omega
  simp [level, loc, corner, rankFrom, ZMod.val_natCast_of_lt hk', height]

theorem rank_neighbor {a b c : ZMod L} (hk : 2 * k < L)
    (ha : Nat.dist (rankFrom c a) k < k) (hb : a + 1 = b ∨ b + 1 = a) :
    Nat.dist (rankFrom c b) k ≤ Nat.dist (rankFrom c a) k + 1 := by
  have hs (x y : ZMod L) (h : x + 1 = y) :
      rankFrom c y = (rankFrom c x + 1) % L := by
    unfold rankFrom
    rw [← h, add_sub_right_comm, ZMod.val_add, ZMod.val_one]
  unfold Nat.dist at *
  rcases hb with h | h
  · rw [hs _ _ h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have ht := hs _ _ h
    have hl : rankFrom c b < L := ZMod.val_lt _
    rcases lt_or_eq_of_le (show rankFrom c b + 1 ≤ L by omega) with hu | hu
    · rw [Nat.mod_eq_of_lt hu] at ht
      omega
    · rw [hu, Nat.mod_self] at ht
      omega

theorem level_neighbor (hk : 2 * k < L) (ha : level o k v < k) (hb : (TG).Adj v w) :
    level o k w ≤ level o k v + 1 := by
  unfold level loc height at *
  dsimp only at ha ⊢
  rcases hb with ⟨he, h⟩ | ⟨he, h⟩
  · have ht := rank_neighbor hk (max_lt_iff.mp ha).1 h
    rw [← he]
    omega
  · have ht := rank_neighbor hk (max_lt_iff.mp ha).2 h
    rw [← he]
    omega

theorem height_const (hr : r ≤ k) (P : ℕ → ℕ → Prop)
    (hx : ∀ i j, height k i j = r → height k (i + 1) j = r → (P i j ↔ P (i + 1) j))
    (hy : ∀ i j, height k i j = r → height k i (j + 1) = r → (P i j ↔ P i (j + 1)))
    {a b : ℕ} (hab : height k a b = r) :
    P (k - r) (k - r) ↔ P a b := by
  have hrow (i j : ℕ) (hi : Nat.dist i k ≤ r) (hj : Nat.dist j k = r) :
      P (k - r) j ↔ P i j := by
    have h : k - r ≤ i := by unfold Nat.dist at hi; omega
    induction i, h using Nat.le_induction with
    | base => rfl
    | succ i h ih =>
      unfold Nat.dist at hi hj
      refine (ih (by unfold Nat.dist; omega)).trans (hx i j ?_ ?_) <;>
        unfold height Nat.dist <;> omega
  have hcol (i j : ℕ) (hi : Nat.dist i k = r) (hj : Nat.dist j k ≤ r) :
      P i (k - r) ↔ P i j := by
    have h : k - r ≤ j := by unfold Nat.dist at hj; omega
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      unfold Nat.dist at hi hj
      refine (ih (by unfold Nat.dist; omega)).trans (hy i j ?_ ?_) <;>
        unfold height Nat.dist <;> omega
  have h₀ : Nat.dist (k - r) k = r := by unfold Nat.dist; omega
  unfold height at hab
  rcases max_choice (Nat.dist a k) (Nat.dist b k) with h | h
  · exact (hrow a _ (by omega) h₀).trans (hcol a b (by omega) (by omega))
  · exact (hcol _ b h₀ (by omega)).trans (hrow a b (by omega) (by omega))

theorem layer_const (hk : 2 * k < L) (hr : r ≤ k) (P : TV → Prop)
    (h : ∀ a b, level o k a = r → level o k b = r → (TG).Adj a b → (P a ↔ P b))
    (hv : level o k v = r) (hw : level o k w = r) : P v ↔ P w := by
  let z (i j : ℕ) : TV := (o.1 + i, o.2 + j)
  have hz (i j : ℕ) (hij : height k i j = r) : level o k (z i j) = r := by
    have hi : i < L := by unfold height Nat.dist at hij; omega
    have hj : j < L := by unfold height Nat.dist at hij; omega
    simpa only [z, level, loc, rankFrom, add_sub_cancel_left, ZMod.val_natCast_of_lt hi,
      ZMod.val_natCast_of_lt hj] using hij
  have hc (a : TV) (ha : level o k a = r) : P (z (k-r) (k-r)) ↔ P a := by
    have he : z (loc o a).1 (loc o a).2 = a := by simp [z, loc, rankFrom]
    refine (height_const hr (fun i j ↦ P (z i j)) ?_ ?_ ha).trans (by rw [he])
    · intro i j hi hj
      refine h _ _ (hz _ _ hi) (hz _ _ hj) ?_
      simpa only [z, Nat.cast_succ, ← add_assoc] using
        torusGraph_adj_right (o.1 + (i : ZMod L)) (o.2 + (j : ZMod L))
    · intro i j hi hj
      refine h _ _ (hz _ _ hi) (hz _ _ hj) ?_
      simpa only [z, Nat.cast_succ, ← add_assoc] using
        torusGraph_adj_up (o.1 + (i : ZMod L)) (o.2 + (j : ZMod L))
  exact (hc v hv).symm.trans (hc w hw)

def squareWindow (k : ℕ) (v : TV) := Finset.univ.filter fun x ↦ level (corner k v) k x ≤ k

omit [Fact (1 < L)] in
theorem window_card (k : ℕ) (v : TV) : (squareWindow k v).card ≤ (2 * k + 1) ^ 2 := by
  let R := Finset.range (2 * k + 1)
  have he : (squareWindow k v).image (loc (corner k v)) ⊆ R ×ˢ R := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hh := (Finset.mem_filter.mp hx).2
    unfold level height Nat.dist at hh
    simp only [R, Finset.mem_product, Finset.mem_range]
    omega
  simpa only [Finset.card_image_of_injective _ (loc_injective _), Finset.card_product, R,
    Finset.card_range, sq] using Finset.card_le_card he

end PEPSProofs.AmplitudeFinitePowers

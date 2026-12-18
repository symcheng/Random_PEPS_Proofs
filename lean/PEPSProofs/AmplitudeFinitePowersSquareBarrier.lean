import PEPSProofs.AmplitudeFinitePowersSquareLayer
import PEPSProofs.AmplitudeFinitePowersPatches

/-! A chain of inactive sites forces a cost on each layer of a local determinant that survives cancellation. -/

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

theorem unused_layer (o : TV) (h : (freeCut TG O B).card < k) :
    ∃ r ∈ Finset.Icc 1 k, r ∉ (freeCut TG O B).image (fun e ↦ level o k e.val.1) := by
  by_contra! hn
  have hu : Finset.Icc 1 k ⊆ (freeCut TG O B).image (fun e ↦ level o k e.val.1) := hn
  have hl := (Finset.card_le_card hu).trans Finset.card_image_le
  rw [Nat.card_Icc] at hl
  omega

theorem layer_no_jump (ho : Disjoint O (squareWindow k v)) (hr : r ≤ k)
    (hn : r ∉ (freeCut TG O B).image (fun e ↦ level (corner k v) k e.val.1))
    (a b : TV) (ha : level (corner k v) k a = r) (hb : level (corner k v) k b = r)
    (hab : (TG).Adj a b) : a ∈ B ↔ b ∈ B := by
  have h₁ : a ∉ O := Finset.disjoint_right.mp ho
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.le.trans hr⟩)
  have h₂ : b ∉ O := Finset.disjoint_right.mp ho
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.le.trans hr⟩)
  by_contra h
  apply hn
  refine Finset.mem_image.mpr ⟨Edge.ofAdj hab, ?_, ?_⟩
  · rcases Edge.ofAdj_endpoints hab with ⟨he, hf⟩ | ⟨he, hf⟩ <;>
      simp only [freeCut, Finset.mem_filter, Finset.mem_univ, true_and, edgeTouches,
        he, hf] <;> tauto
  · rcases Edge.ofAdj_endpoints hab with ⟨he, _⟩ | ⟨he, _⟩
    · exact (congrArg (level (corner k v) k) he).trans ha
    · exact (congrArg (level (corner k v) k) he).trans hb

theorem square_barrier (hk : 2 * k < L) (ho : Disjoint O (squareWindow k v))
    (hs : ∀ r ∈ Finset.Icc 1 k, ∃ a ∉ S, level (corner k v) k a = r) :
    LocalBarrier TG O S v k := by
  intro B hb hc
  let ℓ := level (corner k v) k
  obtain ⟨r, hr, hn⟩ := unused_layer (corner k v) hc
  obtain ⟨w, hw, hw'⟩ := hs r hr
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
  have hu (x : TV) (hx : ℓ x = r) : x ∉ B := fun hx' ↦ hw (hb
    ((layer_const hk hr₂ (fun z ↦ z ∈ B) (layer_no_jump ho hr₂ hn) hx hw').mp hx'))
  let I := Finset.univ.filter (fun x ↦ ℓ x ≤ r)
  have hi : I ⊆ squareWindow k v := fun x h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.trans hr₂⟩
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (level_origin hk v).le.trans
    (Nat.zero_le _)⟩, ho.symm.mono_left hi, ?_⟩
  intro a ha b hbb hab
  obtain ⟨ha', ha''⟩ := Finset.mem_inter.mp ha
  have ht : ℓ a < r := lt_of_le_of_ne (Finset.mem_filter.mp ha'').2 fun he ↦ hu a he ha'
  have hh : ℓ b ≤ r := (level_neighbor hk (ht.trans_le hr₂) hab).trans ht
  have hbi : b ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
  rcases Finset.mem_union.mp hbb with h | h
  · exact Finset.disjoint_left.mp ho h (hi hbi)
  · exact (Finset.mem_sdiff.mp h).2 hbi

theorem chain_meets_layer (hk : 2 * k < L) (hr : r ∈ Finset.Icc 1 k)
    (ht : ((TG).induce (T : Set TV)).Connected) (hl : (2 * k + 1) ^ 2 < T.card)
    (hw : w ∈ T) (ha : (TG).Adj v w) :
    ∃ a ∈ T, level (corner k v) k a = r := by
  let ℓ := level (corner k v) k
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hr
  have hv : ℓ v = 0 := level_origin hk _
  have hw' : ℓ w ≤ r := (level_neighbor hk (show ℓ v < k by omega) ha).trans (by rw [level_origin hk]; exact h₁)
  by_contra! hn
  let I := Finset.univ.filter fun x ↦ ℓ x ≤ r
  have hI : I ⊆ squareWindow k v := fun x h ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.trans h₂⟩
  have hc : ClosedIn TG T (T ∩ I) := by
    intro a ha' b hb hab
    obtain ⟨hat, hai⟩ := Finset.mem_inter.mp ha'
    have hs : ℓ a < r := lt_of_le_of_ne (Finset.mem_filter.mp hai).2 (hn a hat)
    exact Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (level_neighbor hk (hs.trans_le h₂) hab).trans hs⟩⟩
  have hs := connected_subset_closed ht (Finset.Subset.refl _) hc hw
    (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩⟩)
  exact hl.not_ge ((Finset.card_le_card (hs.trans (Finset.inter_subset_right.trans hI))).trans
    (window_card _ _))

omit [Fact (1 < L)] in
theorem side_of_chain (hl : (2 * k + 1) ^ 2 < T.card) : 2 * k < L := by
  have hu := T.card_le_univ
  rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin] at hu
  by_contra! hn
  exact hl.not_ge (hu.trans (by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)))

theorem chain_barrier (ho : Disjoint O (squareWindow k v)) (hs : Disjoint T S)
    (ht : ((TG).induce (T : Set TV)).Connected) (hl : (2 * k + 1) ^ 2 < T.card)
    (hw : w ∈ T) (ha : (TG).Adj v w) : LocalBarrier TG O S v k := by
  have hk := side_of_chain hl
  refine square_barrier hk ho fun r hr ↦ ?_
  obtain ⟨a, h, he⟩ := chain_meets_layer hk hr ht hl hw ha
  exact ⟨a, Finset.disjoint_left.mp hs h, he⟩

theorem square_det_mean {P : Finset (TorusVertex L L)} {D : ℕ} [NeZero D]
    (ht : ((TG).induce (T : Set TV)).Connected) (hl : (2 * (2 * k) + 1) ^ 2 < T.card)
    (hw : w ∈ T) (ha : (TG).Adj v w) (hs : Disjoint T S)
    (hi : S ⊆ squareWindow (2 * k) v) (ho : Disjoint O (squareWindow (2 * k) v))
    (hp : P ⊆ O) (X Y : SiteRows TG D 1) :
    let μ := gaussianGraphLaw TG D 1
    Integrable (localDet X Y O P S v) μ ∧
      (∫ x, |localDet X Y O P S v x| ∂μ) ≤
        4 ^ ((4 * k + 1) ^ 2) * ((D : ℝ)⁻¹ ^ k * (partialContraction X O * partialContraction Y P)) := by
  intro μ
  obtain ⟨hu, hd⟩ := (chain_barrier ho hs ht hl hw ha).det_mean hp (ho.mono_right hi) X Y
  refine ⟨hu, hd.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
    (mul_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))))⟩
  apply pow_le_pow_right₀ (by norm_num)
  rw [show 4 * k = 2 * (2 * k) by omega]
  exact (Finset.card_le_card hi).trans (window_card _ _)

omit [Fact (1 < L)] in
theorem rank_reverse {x y : ZMod L} (hk : 2 * k < L)
    (h : Nat.dist (rankFrom (x - (k : ZMod L)) y) k ≤ k) :
    Nat.dist (rankFrom (y - (k : ZMod L)) x) k ≤ k := by
  let n := rankFrom (x - (k : ZMod L)) y
  have hn : n ≤ 2 * k := by unfold Nat.dist at h; unfold n; omega
  have he : x - (y - (k : ZMod L)) = ((2 * k - n : ℕ) : ZMod L) := by
    rw [Nat.cast_sub hn]
    simp only [n, rankFrom, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [rankFrom, he, ZMod.val_natCast_of_lt (show 2 * k - n < L by omega)]
  unfold Nat.dist
  omega

omit [Fact (1 < L)] in
theorem window_reverse (hk : 2 * k < L) (h : w ∈ squareWindow k v) :
    v ∈ squareWindow k w := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    max_le (rank_reverse hk hx) (rank_reverse hk hy)⟩

end PEPSProofs.AmplitudeFinitePowers

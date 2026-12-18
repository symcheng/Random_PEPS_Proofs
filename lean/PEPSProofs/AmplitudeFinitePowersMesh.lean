import PEPSProofs.AmplitudeFinitePowersProjection

/-! Disjoint small cells between grid lines on the square torus, including the periodic seam. -/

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

def rankFrom (o x : ZMod L) := (x - o).val

def loc (o v : TV) := (rankFrom o.1 v.1, rankFrom o.2 v.2)

def onMesh (o : TV) (k : ℕ) (v : TV) := (loc o v).1 % k = 0 ∨ (loc o v).2 % k = 0

instance (o : TV) (k : ℕ) (v : TV) : Decidable (onMesh o k v) := by
  unfold onMesh
  infer_instance

def cell (o : TV) (k : ℕ) (v : TV) := ((loc o v).1 / k, (loc o v).2 / k)

def retained (o : TV) (k : ℕ) (S : Finset TV) := S.filter fun v ↦ ¬ onMesh o k v

omit [Fact (1 < L)] in
theorem loc_injective (o : TV) : Function.Injective (loc o) := by
  have h (a : ZMod L) : Function.Injective (rankFrom a) := by
    intro x y he
    have he' : ((x - a).val : ZMod L) = (y - a).val := congrArg (Nat.cast (R := ZMod L)) he
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he'
    exact sub_left_inj.mp he'
  intro x y he
  exact Prod.ext (h _ (congrArg Prod.fst he)) (h _ (congrArg Prod.snd he))

theorem cell_step {a b c : ZMod L} (h : a + 1 = b) (hn : rankFrom c b % k ≠ 0) :
    rankFrom c a / k = rankFrom c b / k := by
  have ht : rankFrom c b = (rankFrom c a + 1) % L := by
    unfold rankFrom
    rw [← h, add_sub_right_comm, ZMod.val_add, ZMod.val_one]
  have hl : rankFrom c a < L := ZMod.val_lt _
  have hu : rankFrom c a + 1 < L := by
    by_contra! he
    rw [ht, show rankFrom c a + 1 = L by omega, Nat.mod_self, Nat.zero_mod] at hn
    exact hn rfl
  rw [ht, Nat.mod_eq_of_lt hu] at hn ⊢
  exact (Nat.succ_div_of_mod_ne_zero hn).symm

theorem cell_adj (h : (TG).Adj v w) (hv : ¬onMesh o k v) (hw : ¬onMesh o k w) :
    cell o k v = cell o k w := by
  obtain ⟨hx, hy⟩ := not_or.mp hv
  obtain ⟨hx', hy'⟩ := not_or.mp hw
  unfold cell loc
  rcases h with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
  · rw [h₁, cell_step h₂ (c := o.1) hx']
  · rw [h₁, cell_step h₂ (c := o.1) hx]
  · rw [h₁, cell_step h₂ (c := o.2) hy']
  · rw [h₁, cell_step h₂ (c := o.2) hy]

def blockOf (o : TV) (k : ℕ) (R : Finset TV) (v : TV) :=
  R.filter (fun x ↦ cell o k x = cell o k v)

def tiles (o : TV) (k : ℕ) (S : Finset TV) :=
  let R := retained o k S
  R.image (blockOf o k R)

omit [NeZero L] [Fact (1 < L)] in
theorem tiles_union (o : TV) (k : ℕ) (S : Finset TV) :
    (tiles o k S).biUnion id = retained o k S := by
  ext v
  constructor
  · intro hv
    obtain ⟨A, ha, hx⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hx).1
  · intro hv
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hv,
      Finset.mem_filter.mpr ⟨hv, rfl⟩⟩

theorem tiles_separated (o : TV) (k : ℕ) (S : Finset TV) :
    SeparatedBlocks TG (tiles o k S) := by
  have hf {A B : Finset TV} (ha : A ∈ tiles o k S) (hb : B ∈ tiles o k S)
      {x y : TV} (hx : x ∈ A) (hy : y ∈ B) (he : x = y ∨ (TG).Adj x y) : A = B := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hy⟩ := Finset.mem_filter.mp hy
    have hh : cell o k x = cell o k y := he.elim (congrArg _)
      (fun h ↦ cell_adj h (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    simp only [blockOf, ← hx, ← hy, hh]
  exact ⟨fun _ ha _ hb hn ↦ Finset.disjoint_left.mpr fun _ hx hy ↦ hn (hf ha hb hx hy (.inl rfl)),
    fun _ ha _ hb hn _ hx _ hy h ↦ hn (hf ha hb hx hy (.inr h))⟩

omit [Fact (1 < L)] in
theorem tiles_size (hk : 0 < k) {A : Finset TV} (ha : A ∈ tiles o k S) : A.card ≤ k ^ 2 := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
  let f := fun x ↦ ((loc o x).1 % k, (loc o x).2 % k)
  let U := (Finset.range k) ×ˢ (Finset.range k)
  have hu : U.card = k ^ 2 := by simp [U, sq]
  rw [← hu]
  refine Finset.card_le_card_of_injOn f (fun x _ ↦ Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk), Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩) ?_
  intro x hx y hy he
  have hd : cell o k x = cell o k y :=
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hind (u v : ℕ) (hdiv : u / k = v / k) (hmod : u % k = v % k) : u = v :=
    (Nat.div_add_mod u k).symm.trans (by rw [hdiv, hmod, Nat.div_add_mod])
  exact loc_injective o (Prod.ext (hind _ _ (congrArg Prod.fst hd) (congrArg Prod.fst he))
    (hind _ _ (congrArg Prod.snd hd) (congrArg Prod.snd he)))

end PEPSProofs.AmplitudeFinitePowers

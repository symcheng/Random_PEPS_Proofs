import PEPSProofs.AmplitudeFinitePowersLocal
import PEPSProofs.AmplitudeFinitePowersRename

/-! A fixed finite square in the integer lattice embeds around every site of a sufficiently large torus. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph
open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn (integerSquareGraph supportBoundaryCount_add_twice_internal)

abbrev Window (r : ℕ) := ↥(integerOffsetBox r)

def windowGraph (r : ℕ) : SimpleGraph (Window r) :=
  integerSquareGraph.induce (integerOffsetBox r : Set (ℤ × ℤ))

variable {r : ℕ}

scoped instance windowOrder : LinearOrder (Window r) :=
  LinearOrder.lift' (fun z ↦ toLex z.val) (fun _ _ h ↦ Subtype.ext (toLex.injective h))

scoped instance windowAdj : DecidableRel (windowGraph r).Adj := Classical.decRel _

theorem window_mem (z : Window r) : inOffsetBox r z.val := by
  exact mem_integerOffsetBox.mp z.property

def windowWeight (A : Finset (Window r)) : ℕ :=
  2 * A.card - ((windowGraph r).induce (A : Set (Window r))).edgeFinset.card

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def windowMap (hL : 2 * r + 3 ≤ L) (v : TV) : windowGraph r ↪g TG where
  toFun z := torusOffset v z.val
  inj' := fun x y h ↦ Subtype.ext (torusOffset_inj_of_inBox (by omega : 2 * r < L) v
    (window_mem x) (window_mem y) h)
  map_rel_iff' := by
    intro x y
    obtain ⟨hy₁, hy₂⟩ := window_mem y
    exact torusOffset_adj_iff hL v (window_mem x) (w := y.val) ⟨by omega, by omega⟩

def windowSites (hL : 2 * r + 3 ≤ L) (v : TV) : Finset TV :=
  Finset.univ.map (windowMap hL v).toEmbedding

theorem ball_subset_window (hL : 2 * r + 3 ≤ L) (v : TV) :
    torusPrefixBall v r ⊆ windowSites hL v := by
  intro u hu
  obtain ⟨z, hz, he⟩ := torusPrefixBall_fits_offsetBox hu
  exact Finset.mem_map.mpr ⟨⟨z, mem_integerOffsetBox.mpr hz⟩, Finset.mem_univ _, he⟩

theorem window_fitsChart (hL : 2 * r + 3 ≤ L) (v : TV) :
    FitsChart (windowSites hL v) := by
  let t : ℤ := r + 1
  have ht : |t| ≤ ((r + 1 : ℕ) : ℤ) := by rw [abs_le]; unfold t; omega
  have hi {z w : ℤ × ℤ} := torusOffset_inj_of_inBox (by omega : 2 * (r + 1) < L) v
    (z := z) (w := w)
  refine ⟨v.1 + (t : ZMod L), v.2 + (t : ZMod L), ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, he⟩ := Finset.mem_map.mp hy
    obtain ⟨ha, hb⟩ := window_mem z
    have hx := congrArg Prod.fst he
    have eq : z.val = (t, z.val.2) :=
      hi ⟨by omega, by omega⟩ ⟨ht, by dsimp; omega⟩ (Prod.ext hx rfl)
    have hh := congrArg Prod.fst eq
    change z.val.1 = t at hh
    have := le_abs_self z.val.1
    unfold t at hh
    omega
  · intro x hx
    obtain ⟨z, _, he⟩ := Finset.mem_map.mp hx
    obtain ⟨ha, hb⟩ := window_mem z
    have hy := congrArg Prod.snd he
    have eq : z.val = (z.val.1, t) :=
      hi ⟨by omega, by omega⟩ ⟨by dsimp; omega, ht⟩ (Prod.ext rfl hy)
    have hh := congrArg Prod.snd eq
    change z.val.2 = t at hh
    have := le_abs_self z.val.2
    unfold t at hh
    omega

variable [Fact (2 < L)]

theorem window_weight_eq (hL : 2 * r + 3 ≤ L) (v : TV) (A : Finset (Window r)) :
    halfPerimeter (A.map (windowMap hL v).toEmbedding) = windowWeight A := by
  let B := A.map (windowMap hL v).toEmbedding
  have h := supportBoundaryCount_add_twice_internal TG B
  have hd : (∑ x ∈ B, (TG).degree x) = 4 * B.card := by
    simp [torus_degree_four, Nat.mul_comm]
  rw [← twice_halfPerimeter, hd] at h
  have he := (patchIso (windowMap hL v) A).card_edgeFinset_eq
  unfold windowWeight
  rw [he]
  have hc : B.card = A.card := Finset.card_map _
  change halfPerimeter B = 2 * A.card - ((TG).induce (B : Set TV)).edgeFinset.card
  omega

theorem localWeight_map (hL : 2 * r + 3 ≤ L) (v : TV) (h : ℕ) (A : Finset (Window r)) :
    localWeight h (A.map (windowMap hL v).toEmbedding) = windowWeight A := by
  have hs : A.map (windowMap hL v).toEmbedding ⊆ windowSites hL v :=
    Finset.map_subset_map.mpr (Finset.subset_univ _)
  rw [((window_fitsChart hL v).mono hs).weight_eq, window_weight_eq]

theorem windowWeight_pos (A : Finset (Window r)) (ha : A.Nonempty) : 0 < windowWeight A := by
  let N := 2 * r + 3
  let : NeZero N := ⟨by unfold N; omega⟩
  let : Fact (1 < N) := ⟨by unfold N; omega⟩
  let : Fact (2 < N) := ⟨by unfold N; omega⟩
  rw [← localWeight_map (L := N) le_rfl (0 : TorusVertex N N) 1 A]
  exact localWeight_pos (by decide) _ (Finset.map_nonempty.mpr ha)

end PEPSProofs.AmplitudeFinitePowers

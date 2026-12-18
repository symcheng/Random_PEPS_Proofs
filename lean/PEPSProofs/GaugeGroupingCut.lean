import TNLean.PEPS.TorusLatticeGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A wire of more than `B` sites must cross the blocks of any admissible partition. -/

open TNLean.PEPS

namespace PEPSProofs.GaugeGrouping

variable {V Labels : Type*}

/-- Only edges whose endpoints belong to the same block. Its connected components
are exactly the connected components of the induced block subgraphs. -/
def withinBlockGraph (G : SimpleGraph V) (block : V → Labels) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ block a = block b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a h.1⟩

/-- The partition labels may be arbitrary, including a block with multiple disconnected parts. -/
def BlockComponentsBounded (G : SimpleGraph V) (block : V → Labels) (B : ℕ) : Prop :=
  ∀ c : (withinBlockGraph G block).ConnectedComponent, Nat.card c.supp ≤ B

/-- An injective path of `B+1` sites has an edge with different labels. -/
theorem exists_wire_crossing [Finite V] (G : SimpleGraph V) (block : V → Labels) (B : ℕ)
    (hbound : BlockComponentsBounded G block B) (wire : Fin (B + 1) ↪ V)
    (hstep : ∀ i : Fin B, G.Adj (wire i.castSucc) (wire i.succ)) :
    ∃ i : Fin B, block (wire i.castSucc) ≠ block (wire i.succ) := by
  by_contra! h
  let H := withinBlockGraph G block
  let c := H.connectedComponentMk (wire 0)
  have hstep' (i : Fin B) : H.Adj (wire i.castSucc) (wire i.succ) := ⟨hstep i, h i⟩
  have hmem (i : Fin (B + 1)) : wire i ∈ c.supp := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact (c.mem_supp_congr_adj (hstep' i)).mp hi
  have hcard := Nat.card_le_card_of_injective (fun i ↦ (⟨wire i, hmem i⟩ : c.supp))
    (fun i j h ↦ wire.injective (congrArg Subtype.val h))
  rw [Nat.card_fin] at hcard
  exact (Nat.not_succ_le_self B) (hcard.trans (hbound c))

/-- A segment of cyclically consecutive sites is injective if it does not exceed the torus width. -/
noncomputable def torusHorizontalWire {L B : ℕ} [NeZero L] (hfit : B + 1 ≤ L)
    (a b : ZMod L) : Fin (B + 1) ↪ TorusVertex L L where
  toFun i := (a + i.val, b)
  inj' := by
    intro i j h
    have he : (i.val : ZMod L) = (j.val : ZMod L) := add_left_cancel (congrArg Prod.fst h)
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hfit),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hfit)] at hv
    exact Fin.ext hv

theorem torusHorizontalWire_adj {L B : ℕ} [NeZero L] [Fact (1 < L)] (hfit : B + 1 ≤ L)
    (a b : ZMod L) (i : Fin B) :
    (torusGraph L L).Adj (torusHorizontalWire hfit a b i.castSucc)
      (torusHorizontalWire hfit a b i.succ) := by
  change (torusGraph L L).Adj (a + (i.val : ZMod L), b) (a + ((i.val + 1 : ℕ) : ZMod L), b)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact torusGraph_adj_right _ _

/-- One crossing can be selected on each of the three disjoint rows, for every admissible
partition, including partitions selected after the input is known. -/
theorem exists_three_torus_crossings {L B : ℕ} [NeZero L] [Fact (1 < L)] (hfit : B + 1 ≤ L)
    (block : TorusVertex L L → Labels) (hbound : BlockComponentsBounded (torusGraph L L) block B)
    (a : ZMod L) (row : Fin 3 ↪ ZMod L) :
    ∃ crossing : Fin 3 → Fin B, ∀ k,
      block (torusHorizontalWire hfit a (row k) (crossing k).castSucc) ≠
        block (torusHorizontalWire hfit a (row k) (crossing k).succ) := by
  classical
  choose crossing hcross using fun k : Fin 3 ↦ exists_wire_crossing (torusGraph L L) block B
    hbound (torusHorizontalWire hfit a (row k)) (torusHorizontalWire_adj hfit a (row k))
  exact ⟨crossing, hcross⟩

end PEPSProofs.GaugeGrouping

import PEPSProofs.ReadoutDeletionEightShapeGeometry

/-! For a fixed binary coloring the shape-matching events are disjoint:
forcing the occupied support and its empty outer ring identifies the
component of the root. This applies to every translated tile partition. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sample set contains all occupied vertices of the support and
none of the neighboring vertices outside it. -/
def readoutEightMatchesShape (sample S : Finset V) : Prop :=
  S ⊆ sample ∧ Disjoint (neighborhoodRing G S) sample

instance (sample S : Finset V) : Decidable (readoutEightMatchesShape G sample S) := by
  unfold readoutEightMatchesShape
  infer_instance

private theorem mem_of_matching_adj {sample S : Finset V}
    (h : readoutEightMatchesShape G sample S) {v w : V}
    (hv : v ∈ S) (hw : w ∈ sample) (e : G.Adj v w) :
    w ∈ S := by
  by_contra hn
  have hRing : w ∈ neighborhoodRing G S :=
    Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr e, hn⟩⟩
  exact Finset.disjoint_left.mp h.2 hRing hw

private theorem matching_walk_stays {sample S T : Finset V}
    (hS : S ⊆ sample) (hT : readoutEightMatchesShape G sample T)
    {u v : S} (w : (G.induce (S : Set V)).Walk u v) :
    u.val ∈ T → v.val ∈ T := by
  induction w with
  | nil => exact id
  | @cons a b c e _ ih =>
    intro ha
    exact ih (mem_of_matching_adj G hT ha (hS b.property) e)

/-- Two matching connected supports containing the same root coincide. -/
theorem readoutEight_matchingShape_unique {sample S T : Finset V} {root : V}
    (hSr : root ∈ S) (hTr : root ∈ T)
    (hSconn : (G.induce (S : Set V)).Connected) (hTconn : (G.induce (T : Set V)).Connected)
    (hS : readoutEightMatchesShape G sample S) (hT : readoutEightMatchesShape G sample T) :
    S = T := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨walk⟩ := hSconn.preconnected ⟨root, hSr⟩ ⟨v, hv⟩
    exact matching_walk_stays G hS.1 hT walk hTr
  · intro v hv
    obtain ⟨walk⟩ := hTconn.preconnected ⟨root, hTr⟩ ⟨v, hv⟩
    exact matching_walk_stays G hT.1 hS walk hSr

/-- A normalized finite law of occupied colorings assigns total probability
at most one to the matching events for any distinct connected rooted
supports. The law need not be spatially independent for this step. -/
theorem readoutEight_matchingShape_sum_le_one {A : Type*} [Fintype A]
    (root : V) (support : A → Finset V) (hSupport : Function.Injective support)
    (hroot : ∀ a, root ∈ support a)
    (hconnected : ∀ a, (G.induce (support a : Set V)).Connected)
    (prob : Finset V → ℝ) (hprob : ∀ sample, 0 ≤ prob sample) (hnorm : ∑ sample, prob sample = 1) :
    (∑ a, ∑ sample, if readoutEightMatchesShape G sample (support a) then prob sample else 0) ≤ 1 := by
  classical
  rw [Finset.sum_comm, ← hnorm]
  apply Finset.sum_le_sum fun sample _ ↦ ?_
  rw [← Finset.sum_filter]
  let matching : Finset A := Finset.univ.filter
    (fun i ↦ readoutEightMatchesShape G sample (support i))
  have hSingle : matching.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact hSupport (readoutEight_matchingShape_unique G (hroot a) (hroot b) (hconnected a)
      (hconnected b) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  change ∑ _a ∈ matching, prob sample ≤ prob sample
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hprob sample) (by exact_mod_cast hSingle)

end Graph

end PEPSProofs.ReadoutBorn

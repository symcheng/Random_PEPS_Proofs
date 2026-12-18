import PEPSProofs.ReadoutContourCountTorusSum

/-! Disjoint root-cluster events in the row and column measures of the bias bound. -/

open PEPSProofs.ReadoutBorn TNLean.PEPS

namespace PEPSProofs.BiasConstant

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupied sites in the support and empty sites on its outer vertex boundary. -/
def Prescribed (S : Finset V) (x : V → Bool) : Prop :=
  (∀ v ∈ S, x v = true) ∧ (∀ v ∈ neighborhoodRing G S, x v = false)

noncomputable instance decidablePrescribed (S : Finset V) (x : V → Bool) :
    Decidable (Prescribed G S x) := by
  classical
  exact Classical.propDecidable _

variable {G}

/-- An occupied walk in `S` cannot leave `T` through its empty boundary. -/
private theorem Prescribed.mem_of_walk {S T : Finset V} {x : V → Bool}
    (hS : Prescribed G S x) (hT : Prescribed G T x) {u v : S}
    (walk : (G.induce (S : Set V)).Walk u v) : u.val ∈ T → v.val ∈ T := by
  induction walk with
  | nil => exact id
  | @cons a b _ hab _ ih =>
    intro ha
    apply ih
    by_contra hb
    have hRing : b.val ∈ neighborhoodRing G T :=
      Finset.mem_biUnion.mpr ⟨a.val, ha,
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hab, hb⟩⟩
    cases (hS.1 b.val b.property).symm.trans (hT.2 b.val hRing)

end Graph

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- At most one connected support containing the root can be prescribed. -/
theorem prescribed_unique {root : TorusVertex L L} {n : ℕ} {S T : RootedTorusSupport root n}
    {x : TorusVertex L L → Bool} (hS : Prescribed (torusGraph L L) S.val x)
    (hT : Prescribed (torusGraph L L) T.val x) : S = T := by
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [S.property.2.1, T.property.2.1])
  intro v hv
  obtain ⟨walk⟩ := S.property.2.2 ⟨root, S.property.1⟩ ⟨v, hv⟩
  exact hS.mem_of_walk hT walk T.property.1

/-- For either measure, a fixed configuration contributes to at most one root
cluster of size `n`. The bound also holds for unnormalized nonnegative weights. -/
theorem sum_prescribed_le [Fact (2 < L)] (root : TorusVertex L L) (n : ℕ)
    (p : (TorusVertex L L → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ S : RootedTorusSupport root n, ∑ x,
      if Prescribed (torusGraph L L) S.val x then p x else 0) ≤ ∑ x, p x := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h : ∃ S : RootedTorusSupport root n, Prescribed (torusGraph L L) S.val x
  · obtain ⟨S, hS⟩ := h
    rw [Finset.sum_eq_single_of_mem S (Finset.mem_univ _), ite_eq_left hS]
    intro T _ hne
    exact ite_eq_right fun hT ↦ hne (prescribed_unique hT hS)
  · rw [Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun hS ↦ h ⟨S, hS⟩]
    exact hp x

end PEPSProofs.BiasConstant

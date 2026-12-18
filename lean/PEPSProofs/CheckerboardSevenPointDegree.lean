import PEPSProofs.ReadoutContourCountPeeling
import TNLean.PEPS.Examples.HoneycombCluster
import PEPSProofs.CheckerboardSevenPointBlock

/-! Match the row exponent to the exact support degree used by the reverse moves. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

theorem point_bond_iff (T : Finset V) (e : IncidentEdge G v) :
    e.val ∈ bonds G {v} T ↔ e.other ∈ T := by
  have h := e.property
  have hn := e.val.property.1.ne
  rw [mem_bonds, IncidentEdge.other]
  simp only [Finset.mem_singleton]
  split <;> grind

def bondSites (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    ↥(bonds G {v} T) ≃ {e : IncidentEdge G v // e.other ∈ T} where
  toFun e :=
    let f : IncidentEdge G v := ⟨e.val,by
      rcases mem_bonds.mp e.property with h | h
      · exact Or.inl (Finset.mem_singleton.mp h.1)
      · exact Or.inr (Finset.mem_singleton.mp h.2)⟩
    ⟨f,(point_bond_iff T f).mp e.property⟩
  invFun i := ⟨i.val.val,(point_bond_iff T i.val).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def neighborSites (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    {e : IncidentEdge G v // e.other ∈ T} ≃ ↥(T.filter (G.Adj v)) :=
  (Equiv.subtypeEquiv (incidentEdgeEquivNeighborFinset G v)
    (p := fun e ↦ e.other ∈ T) (q := fun w ↦ w.val ∈ T) (fun _ ↦ Iff.rfl)).trans
    { toFun w := ⟨w.val.val,Finset.mem_filter.mpr
        ⟨w.property,(G.mem_neighborFinset v _).mp w.val.property⟩⟩
      invFun w := ⟨⟨w.val,(G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp w.property).2⟩,
        (Finset.mem_filter.mp w.property).1⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem point_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    (bonds G {v} T).card = supportDegree G T v := by
  have h := Fintype.card_congr ((bondSites G v T).trans (neighborSites G v T))
  simpa only [Fintype.card_coe, supportDegree] using h

theorem active_cost [NeZero D] (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {L : Records G D {v} T → B → Rim G {v} → Fin D} (hL : Distinct L)
    (hz : ∀ k b, plug (R := {v}) (S := S) (fun _ ↦ 0) (L k b) = L k b)
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (r : ℝ) (ψ : Input B J) :
    blockCost {v} S L (scaleAt D (powers G {v} T + (bonds G {v} S).card))
      (effectWeight 0 h) U r ψ =
        pointMoment (rowCount (h v) * D ^ supportDegree G (S ∪ T) v) r ψ := by
  rw [point_cost hr hs hd hL hz h U hv, point_degree]

end PEPSProofs.ReadoutBorn.SevenBoundary

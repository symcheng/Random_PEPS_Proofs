import PEPSProofs.CheckerboardSevenPointPull

/-! Use the actual earlier-neighbor count for the singleton charge, including the joining edges. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

theorem point_powers (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    powers G {v} T = (bonds G {v} T).card := by
  have he : middle G {v} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e h
    exact (no_loop (G := G) v).false ⟨e,(Finset.mem_filter.mp h).2⟩
  rw [powers, he, Finset.card_empty, add_zero]

theorem point_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : Disjoint ({v} : Finset V) T) (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S) :
    powers G {v} T + (bonds G {v} S).card = (bonds G {v} (S ∪ T)).card := by
  rw [← powers_collect hr hs hd, point_powers]

theorem point_cost [NeZero D] (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {L : Records G D {v} T → B → Rim G {v} → Fin D} (hL : Distinct L)
    (hz : ∀ k b, plug (R := {v}) (S := S) (fun _ ↦ 0) (L k b) = L k b)
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (r : ℝ) (ψ : Input B J) :
    blockCost {v} S L (scaleAt D (powers G {v} T + (bonds G {v} S).card))
      (effectWeight 0 h) U r ψ =
        pointMoment (rowCount (h v) * D ^ (bonds G {v} (S ∪ T)).card) r ψ := by
  rw [spread_cost, point_count G hr hs hd]
  exact point_moment (spread_distinct hd hL hz) (spread_card G D hr hs hd) h U hv r ψ

theorem point_initial [NeZero D] (ht : Disjoint ({v} : Finset V) T)
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (r : ℝ) :
    initial G D {v} T (effectWeight 0 h) U r =
      pointMoment (rowCount (h v) * D ^ (bonds G {v} T).card) r vacuum := by
  rw [initial, point_powers]
  refine point_moment (start_distinct ht) ?_ h U hv r vacuum
  simp only [Records, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

end PEPSProofs.ReadoutBorn.SevenBoundary

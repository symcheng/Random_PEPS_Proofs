import PEPSProofs.FrontierInduction
import PEPSProofs.FrontierSectors

/-! Connect the cut induction and the four-leg trace-norm readout. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive

open FrontierSectors

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Turn a four-leg mask into the corresponding selected endpoints at a hole. -/
def selectedNeighbors (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) : Finset V :=
  (Finset.univ.filter fun i ↦ choose i = true).map
    (order.toEmbedding.trans (Function.Embedding.subtype fun u ↦ u ∈ G.neighborFinset v))

omit [DecidableEq V] in
theorem selectedNeighbors_subset (v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (choose : Fin 4 → Bool) : selectedNeighbors v order choose ⊆ G.neighborFinset v := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
  exact (order i).property

omit [DecidableEq V] in
theorem selectedNeighbors_card (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) :
    (selectedNeighbors v order choose).card = 4 - omittedCount choose := by
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4))) (fun i ↦ choose i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hc
  rw [selectedNeighbors, Finset.card_map, omittedCount]
  omega

/-- Conditional mean trace-norm decay at the hole from the local projected
moment inequalities. The compatibility hypothesis identifies the random
four-leg matrix with the cut-indexed projected errors. -/
theorem mean_trace_decay_from_local_sector_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hdegree : ∀ u, G.degree u = 4)
    (w v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (error : Cut G → ℝ) (hlocal : Cut.LocalSectorBounds w error)
    (Δ : Ω → Matrix (Fin 625) (Fin 625) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (htrace : ∀ᵐ ω ∂μ, (Δ ω).trace = 0) (t : ℕ) (h : t + 1 ≤ G.dist w v)
    (hint : ∀ choose ∈ nonemptyFourSelections,
      Integrable (fun ω ↦ projectedMarginalSquared 4 Unit (fourLegMatrix (Δ ω)) choose) μ)
    (hcompat : ∀ choose ∈ nonemptyFourSelections,
      (∫ ω, projectedMarginalSquared 4 Unit (fourLegMatrix (Δ ω)) choose ∂μ) =
        error (Cut.oneHoleSector v (selectedNeighbors v order choose))) :
    (∫ ω, Matrix.traceNorm (Δ ω) ∂μ) ≤ 50 * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) := by
  apply mean_trace_frontier_five_of_sector_bounds μ Δ hΔ htrace t hint
  intro choose hchoose
  rw [hcompat choose hchoose, ← selectedNeighbors_card v order choose]
  exact Cut.one_hole_projected_frontier_decay hdegree w v error hlocal t h
    (selectedNeighbors v order choose) (selectedNeighbors_subset v order choose)

end PEPSProofs.FrontierFive

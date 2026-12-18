import PEPSProofs.BiasConstantFullPorts
import TNLean.PEPS.RegularRegionCycleRank

/-! The single-copy contraction entering `bias:eq:markedidentity`.
One physical bit at every site and a ket-bra pair on every undirected
bond are summed independently. -/

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph orderedEdgeEquivEdgeSet
  graphBondNetwork graphBondNetwork_torusIncidentFamily torusIncidentFamily)

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Restricting to actual edges is bijective because nonedges carry zero. -/
private theorem sum_single_of_edges {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : (Edge G → PairBit) → (V → Fin 2) → ℂ) :
    (∑ a ∈ singleConfigs G, f (fun e ↦ a.2 (orderedEdgeEquivEdgeSet e).val) a.1) =
      ∑ η, ∑ σ, f η σ := by
  let E := orderedEdgeEquivEdgeSet (Γ := G)
  let pad (η : Edge G → PairBit) (e : Sym2 V) :=
    if h : e ∈ G.edgeSet then η (E.symm ⟨e, h⟩) else 0
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun a _ ↦ (fun e ↦ a.2 (E e).val, a.1))
    (fun b _ ↦ (b.2, pad b.1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro b _
    refine (mem_singleConfigs G _).mpr fun e he ↦ ?_
    rw [SimpleGraph.mem_edgeFinset] at he
    exact dite_eq_right he
  · intro a ha
    refine Prod.ext rfl (funext fun e ↦ ?_)
    change pad _ e = a.2 e
    by_cases he : e ∈ G.edgeSet
    · simp only [pad, dite_eq_left he, E.apply_symm_apply]
    · simp only [pad, dite_eq_right he]
      exact ((mem_singleConfigs G a).mp ha e (mt SimpleGraph.mem_edgeFinset.mp he)).symm
  · intro b _
    refine Prod.ext (funext fun e ↦ ?_) rfl
    simp only [pad, dite_eq_left (E e).property, E.symm_apply_apply]

/-- Expand `F(U)` on the full torus. The sites outside `U` retain their
all-zero background factors. -/
theorem pinnedNorm_eq_single {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (r : ℂ) (x : nativeTorusSamples L 2 2) (U : Finset (TorusVertex L L)) :
    (pinnedNorm r x U : ℂ) =
      ∑ a ∈ singleConfigs (torusGraph L L),
        ∏ v, copyGram (fullPorts L) (if v ∈ U then r else 0) a v (x v) := by
  let site (v : TorusVertex L L) (q : Fin 4 → PairBit) (_ : Unit) :=
    nativeTorusGram (pinnedRows r x U) v (q 0, q 1, q 2, q 3)
  rw [pinnedNorm, nativeTorusSquaredNorm_eq_gram]
  refine (graphBondNetwork_torusIncidentFamily site (fun _ ↦ ())).symm.trans ?_
  simp only [graphBondNetwork, torusIncidentFamily, site, nativeTorusGram,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← sum_single_of_edges]
  rfl

end PEPSProofs.BiasConstant

import PEPSProofs.FiveFullTorusBridge

/-! Count a symmetric edge contribution in the horizontal and vertical
directions of the torus, as in `fd:sec:sevencount`. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L]

/-- The step used in the cyclic row weights. -/
def east : Equiv.Perm (TorusVertex L L) :=
  Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)

/-- The step used in the cyclic column weights. -/
def north : Equiv.Perm (TorusVertex L L) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

variable [Fact (1 < L)]

theorem east_adj (v : TorusVertex L L) : (torusGraph L L).Adj v (east v) := by
  exact torusGraph_adj_right v.1 v.2

theorem north_adj (v : TorusVertex L L) : (torusGraph L L).Adj v (north v) := by
  exact torusGraph_adj_up v.1 v.2

variable [Fact (2 < L)]

private theorem sum_neighbors (v : TorusVertex L L) (g : TorusVertex L L → ℝ) :
    (∑ u ∈ (torusGraph L L).neighborFinset v, g u) =
      g (east v) + g (east.symm v) + g (north v) + g (north.symm v) := by
  let d : Fin 4 → TorusVertex L L := ![east v, east.symm v, north v, north.symm v]
  have hcard : ((torusGraph L L).neighborFinset v).card = Fintype.card (Fin 4) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, torus_degree_four, Fintype.card_fin]
  have h : (torusGraph L L).neighborFinset v = Finset.univ.image d := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_le.trans_eq ?_)
    · intro u hu
      rw [Finset.mem_image]
      rcases ((torusGraph L L).mem_neighborFinset _ _).mp hu with
        ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
      · exact ⟨0, Finset.mem_univ _, Prod.ext hx hy⟩
      · exact ⟨1, Finset.mem_univ _, east.symm_apply_eq.mpr (Prod.ext hx.symm hy)⟩
      · exact ⟨2, Finset.mem_univ _, Prod.ext hx hy⟩
      · exact ⟨3, Finset.mem_univ _, north.symm_apply_eq.mpr (Prod.ext hx hy.symm)⟩
    · rw [Finset.card_univ, hcard]
  rw [h, Finset.sum_image, Fin.sum_univ_four]
  · rfl
  · exact Finset.card_image_iff.mp (by rw [← h, hcard, Finset.card_univ])

/-- Each undirected edge appears twice in the neighborhood sum and once
among the eastward and northward steps. -/
theorem directions_sum (f : TorusVertex L L → TorusVertex L L → ℝ)
    (hf : ∀ v u, f v u = f u v) :
    (∑ v, ∑ u ∈ (torusGraph L L).neighborFinset v, f v u) =
      2 * ((∑ v, f v (east v)) + ∑ v, f v (north v)) := by
  have reverse (σ : Equiv.Perm (TorusVertex L L)) :
      (∑ v, f v (σ.symm v)) = ∑ v, f v (σ v) := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [σ.symm_apply_apply, hf]
  simp_rw [sum_neighbors, Finset.sum_add_distrib, reverse]
  ring

end PEPSProofs.BiasConstant

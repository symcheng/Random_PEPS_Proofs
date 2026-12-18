import PEPSProofs.GaugeGroupingPhysicalGateStrip

/-! The centers are distinct physical sites and every spectator is fixed to physical zero. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Each center belongs to exactly the tile occupying its six columns. -/
theorem nativePhysicalGateStripCenter_mem_cell {p d k : ℕ} (hL : 8 ≤ L) {a b : ℕ}
    (hx : a + 6 * k < L) (hy : b + 7 ≤ L) (g : Fin k → PhysicalGateTileInstruction p d) (j : Fin k) :
    (nativePhysicalGateStripCenter hL hx hy g j).val ∈
      torusContiguousRectangle (a + 6 * j.val) b 6 7 := by
  have hj := j.isLt
  rw [← gateTileTorusRegion_eq_rectangle hL (show a + 6 * j.val + 6 ≤ L by omega) hy]
  exact (nativeGateTileCenterSite hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L) (g j).1).property

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The physical symbols of a gate strip are recorded on pairwise distinct actual native sites. -/
theorem nativePhysicalGateStripCenter_injective {p d k : ℕ} (hL : 8 ≤ L) {a b : ℕ}
    (hx : a + 6 * k < L) (hy : b + 7 ≤ L) (g : Fin k → PhysicalGateTileInstruction p d) :
    Function.Injective (nativePhysicalGateStripCenter hL hx hy g) := by
  intro i j h
  have hi := nativePhysicalGateStripCenter_mem_cell hL hx hy g i
  have hj := nativePhysicalGateStripCenter_mem_cell hL hx hy g j
  rw [h] at hi
  rw [mem_torusContiguousRectangle] at hi hj
  exact Fin.ext (by omega)

private theorem nativePhysicalGateStripTensor_spectator_zero {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a + 6 * k < L) (hy : b + 7 ≤ L)
    (g : Fin k → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle a b (6 * k) 7)
    (he : ∀ j, v ≠ (nativePhysicalGateStripCenter hL hx hy g j).val)
    (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) (hσ : σ ≠ 0) :
    nativePhysicalGateStripTensor hL a b g v x σ = 0 := by
  have hmem := hv
  rw [mem_torusContiguousRectangle] at hmem
  let j : Fin k := ⟨(v.1.val - a) / 6, by omega⟩
  have hcell : v ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7 := by
    rw [mem_torusContiguousRectangle]
    dsimp [j]
    omega
  rw [nativePhysicalGateStripTensor_eq_tile hL a b g j v hcell]
  unfold nativePhysicalGateTileTensor
  have hc : v ≠ (nativeGateTileCenterSite hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L) (g j).1).val :=
    he j
  rw [ite_eq_right hc]
  exact nativeGateTileTensor_zero_of_physical_ne hL _ _ _ _ v x σ hσ

/-- A nonzero symbol at any spectator eliminates the full strip coefficient. -/
theorem nativePhysicalGateStrip_openRegion_spectator_zero {p d k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a + 6 * k < L) (hy : b + 7 ≤ L)
    (g : Fin k → PhysicalGateTileInstruction p d)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (torusContiguousRectangle a b (6 * k) 7) e} → Fin d)
    (σ : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6 * k) 7} → Fin p)
    (v : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6 * k) 7})
    (hv : ∀ j, v ≠ nativePhysicalGateStripCenter hL hx hy g j) (hσ : σ v ≠ 0) :
    graphOpenRegionNetwork (nativePhysicalGateStripTensor hL a b g)
      (torusContiguousRectangle a b (6 * k) 7) θ σ = 0 := by
  classical
  unfold graphOpenRegionNetwork
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    exact nativePhysicalGateStripTensor_spectator_zero hL hx hy g v.val v.property
      (fun j he ↦ hv j (Subtype.ext he)) _ _ hσ
  · rfl

/-- Every native physical gate-strip entry obeys the one-entry bound of its central matrices. -/
theorem norm_nativePhysicalGateStripTensor_of_entries {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) (a b : ℕ) (g : Fin k → PhysicalGateTileInstruction p d)
    (hg : ∀ j σ i t, ‖(g j).2 σ i t‖ ≤ 1) (v : TorusVertex L L)
    (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativePhysicalGateStripTensor hL a b g v x σ‖ ≤ 1 := by
  unfold nativePhysicalGateStripTensor
  split
  · apply norm_nativePhysicalGateTileTensor_of_entries
    exact hg _
  · simp

end PEPSProofs.GaugeGrouping

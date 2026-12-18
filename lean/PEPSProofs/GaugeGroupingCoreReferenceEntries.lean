import PEPSProofs.GaugeGroupingStripCompile

/-! Coordinate filters on the first of the three routed wires. -/

open Matrix ManyBody TNLean.PEPS
open scoped Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

/-- A two-wire diagonal tile can apply either coordinate test to the lower active wire. -/
noncomputable def gateTileCoordinateFilter (d : ℕ) (keepFirst : Bool) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.diagonal (fun i ↦ if decide (i.2.val < d / 2) = keepFirst then 1 else 0)

theorem norm_gateTileCoordinateFilter_entry {d : ℕ} (keepFirst : Bool) (i j : Fin d × Fin d) :
    ‖gateTileCoordinateFilter d keepFirst i j‖ ≤ 1 := by
  classical
  rw [gateTileCoordinateFilter, Matrix.diagonal_apply]
  split
  · split <;> simp
  · simp

theorem gateTileTrackMatrix_coordinateFilter {d : ℕ} (keepFirst : Bool) :
    gateTileTrackMatrix false (gateTileCoordinateFilter d keepFirst) =
      Matrix.diagonal (fun x : Fin 3 → Fin d ↦ if decide ((x 0).val < d / 2) = keepFirst then 1 else 0) := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp [gateTileTrackMatrix, gateTileTrackData, gateTileCoordinateFilter]
  · rw [Matrix.diagonal_apply_ne _ h]
    by_cases ht : x 2 = y 2
    · have hxy : (y 1, y 0) ≠ (x 1, x 0) := by
        intro he
        apply h
        funext i
        fin_cases i
        · exact congrArg Prod.snd he
        · exact congrArg Prod.fst he
        · exact ht.symm
      change (if x 2 = y 2 then gateTileCoordinateFilter d keepFirst (y 1, y 0) (x 1, x 0) else 0) = 0
      rw [ite_eq_left ht, gateTileCoordinateFilter, Matrix.diagonal_apply_ne _ hxy]
    · exact ite_eq_right ht

private theorem threeWireConfigEquiv_first {d : ℕ} [NeZero d] (x : ThreeWireIndex d) :
    threeWireConfigEquiv d x 0 = x.1 := by
  simp [threeWireConfigEquiv, Fin.insertNthEquiv_zero]

private theorem threeWireConfigEquiv_symm_first {d : ℕ} [NeZero d]
    (x : Config (Qudits (Fin 3) d)) : ((threeWireConfigEquiv d).symm x).1 = x 0 := by
  have h := threeWireConfigEquiv_first ((threeWireConfigEquiv d).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The first coordinate filter is the paper's orthogonal test, in the track basis. -/
theorem gateTileTrackMatrix_coordinateTest {d : ℕ} [NeZero d] :
    gateTileTrackMatrix false (gateTileCoordinateFilter d true) =
      Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) (testMatrix (coordinateTest d)) := by
  classical
  rw [gateTileTrackMatrix_coordinateFilter, testMatrix_coordinateTest]
  ext y x
  by_cases h : y = x
  · subst y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, threeWireConfigEquiv_symm_first]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply_ne _ (fun hh ↦ h ((threeWireConfigEquiv d).symm.injective hh))]

private theorem testMatrix_orthogonal_eq_sub {d : ℕ} [NeZero d] (S : Submodule ℂ (ThreeWire d)) :
    testMatrix Sᗮ = 1 - testMatrix S := by
  apply Matrix.toEuclideanLin.injective
  rw [map_sub, testMatrix, LinearEquiv.apply_symm_apply, testMatrix, LinearEquiv.apply_symm_apply,
    Submodule.starProjection_orthogonal]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

/-- The other choice applies the complementary orthogonal coordinate test. -/
theorem gateTileTrackMatrix_coordinateTest_complement {d : ℕ} [NeZero d] :
    gateTileTrackMatrix false (gateTileCoordinateFilter d false) =
      Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) (testMatrix (coordinateTest d)ᗮ) := by
  classical
  rw [testMatrix_orthogonal_eq_sub, gateTileTrackMatrix_coordinateFilter]
  ext y x
  by_cases h : y = x
  · subst y
    by_cases ht : (x 0).val < d / 2 <;>
      simp [testMatrix_coordinateTest, Matrix.reindex_apply, Matrix.submatrix_apply,
        threeWireConfigEquiv_symm_first, ht]
  · have hn : (threeWireConfigEquiv d).symm y ≠ (threeWireConfigEquiv d).symm x :=
      fun hh ↦ h ((threeWireConfigEquiv d).symm.injective hh)
    simp [h, hn, testMatrix_coordinateTest, Matrix.reindex_apply, Matrix.submatrix_apply]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Entry bounds pass from the placed central gate to every native site in its tile. -/
theorem norm_nativeGateTileTensor_of_entries {p d : ℕ} (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hG : ∀ i j, ‖G i j‖ ≤ 1)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativeGateTileTensor hL a b upper G v x σ‖ ≤ 1 := by
  unfold nativeGateTileTensor
  split
  · unfold gateTileTensor
    split
    · simp
    · split
      · exact hG _ _
      · split <;> simp
  · simp

/-- All native strip entries are bounded by one when every gate or filter entry is. -/
theorem norm_nativeGateStripTensor_of_entries {p d k : ℕ} (hL : 8 ≤ L) (a b : ℕ)
    (g : Fin k → GateTileInstruction d) (hg : ∀ t i j, ‖(g t).2 i j‖ ≤ 1)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativeGateStripTensor hL a b g v x σ‖ ≤ 1 := by
  unfold nativeGateStripTensor
  split
  · apply norm_nativeGateTileTensor_of_entries
    exact hg _
  · simp

end PEPSProofs.GaugeGrouping

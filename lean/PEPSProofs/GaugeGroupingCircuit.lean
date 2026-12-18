import PEPSProofs.GaugeGroupingTests
import Mathlib.Analysis.InnerProductSpace.ProdL2
import QICLean.Algebra.MatrixReindexUnitary
import QICLean.Circuit.Compile.SwapRouting
import QICLean.Circuit.Compile.Universality

/-! The coordinate test and exact neighboring-gate decomposition of the endpoint unitary. -/

open scoped InnerProductSpace Matrix
open Matrix ManyBody QuantumCircuit

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

/-- The coordinate filter keeps the first half of the first wire's labels. -/
noncomputable def coordinateTest (d : ℕ) [NeZero d] : Submodule ℂ (ThreeWire d) :=
  Submodule.span ℂ (Set.range (fun k : {k : ThreeWireIndex d // k.1.val < d / 2} ↦
    EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k.val))

private def keptCoordinatesEquiv (d : ℕ) :
    {k : ThreeWireIndex d // k.1.val < d / 2} ≃ Fin (d / 2) × BellLabels d where
  toFun k := (⟨k.val.1, k.property⟩, k.val.2)
  invFun k := ⟨(⟨k.1, k.1.isLt.trans_le (Nat.div_le_self d 2)⟩, k.2), k.1.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordinateTest_finrank : Module.finrank ℂ (coordinateTest d) = (d / 2) * d ^ 2 := by
  classical
  calc
    _ = Fintype.card {k : ThreeWireIndex d // k.1.val < d / 2} :=
      finrank_span_eq_card ((EuclideanSpace.basisFun (ThreeWireIndex d) ℂ).toBasis.linearIndependent.comp _
        Subtype.val_injective)
    _ = _ := by
      rw [Fintype.card_congr (keptCoordinatesEquiv d)]
      simp [pow_two]

private theorem basis_mem_coordinateTest {k : ThreeWireIndex d} (hk : k.1.val < d / 2) :
    EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k ∈ coordinateTest d :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

private theorem basis_mem_coordinateTest_orthogonal {k : ThreeWireIndex d} (hk : ¬ k.1.val < d / 2) :
    EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k ∈ (coordinateTest d)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  have hs : coordinateTest d ≤ LinearMap.ker
      (innerₛₗ ℂ (EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hjk : k ≠ j.val := fun h ↦ hk (h ▸ j.property)
    exact Orthonormal.inner_eq_zero (EuclideanSpace.basisFun (ThreeWireIndex d) ℂ).orthonormal hjk
  exact inner_eq_zero_symm.mp (hs hv)

/-- In product coordinates the filter is diagonal and depends only on the first wire. -/
theorem testMatrix_coordinateTest :
    testMatrix (coordinateTest d) = diagonal (fun k : ThreeWireIndex d ↦
      if k.1.val < d / 2 then (1 : ℂ) else 0) := by
  apply Matrix.toEuclideanLin.injective
  rw [testMatrix, LinearEquiv.apply_symm_apply]
  apply (EuclideanSpace.basisFun (ThreeWireIndex d) ℂ).toBasis.ext
  intro k
  change (coordinateTest d).starProjection (EuclideanSpace.basisFun _ ℂ k) =
    Matrix.toEuclideanLin (diagonal _) (EuclideanSpace.basisFun _ ℂ k)
  by_cases hk : k.1.val < d / 2
  · rw [Submodule.starProjection_eq_self_iff.mpr (basis_mem_coordinateTest hk)]
    ext l
    rw [Matrix.toLpLin_apply]
    change _ = (diagonal (fun k : ThreeWireIndex d ↦ if k.1.val < d / 2 then 1 else 0) *ᵥ
      (EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k).ofLp) l
    rw [Matrix.mulVec_diagonal]
    by_cases hl : l = k
    · subst l
      simp [hk, EuclideanSpace.basisFun_apply]
    · simp [hl, EuclideanSpace.basisFun_apply]
  · have hzero : (coordinateTest d).starProjection (EuclideanSpace.basisFun _ ℂ k) = 0 := by
      rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
      exact (coordinateTest d).orthogonalProjectionOnto_eq_zero_iff.mpr
        (basis_mem_coordinateTest_orthogonal hk)
    rw [hzero]
    ext l
    rw [Matrix.toLpLin_apply]
    change _ = (diagonal (fun k : ThreeWireIndex d ↦ if k.1.val < d / 2 then 1 else 0) *ᵥ
      (EuclideanSpace.basisFun (ThreeWireIndex d) ℂ k).ofLp) l
    rw [Matrix.mulVec_diagonal]
    by_cases hl : l = k
    · subst l
      simp [hk, EuclideanSpace.basisFun_apply]
    · simp [hl, EuclideanSpace.basisFun_apply]

private noncomputable def subspaceIsometry (S T : Submodule ℂ (ThreeWire d))
    (h : Module.finrank ℂ S = Module.finrank ℂ T) : S ≃ₗᵢ[ℂ] T :=
  (stdOrthonormalBasis ℂ S).repr.trans
    ((stdOrthonormalBasis ℂ T).reindex (finCongr h.symm)).repr.symm

private theorem orthogonal_finrank_eq (S T : Submodule ℂ (ThreeWire d))
    (h : Module.finrank ℂ S = Module.finrank ℂ T) :
    Module.finrank ℂ Sᗮ = Module.finrank ℂ Tᗮ := by
  have hs := S.finrank_add_finrank_orthogonal
  have ht := T.finrank_add_finrank_orthogonal
  omega

private noncomputable def coordinateChange (S T : Submodule ℂ (ThreeWire d))
    (h : Module.finrank ℂ S = Module.finrank ℂ T) : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d :=
  (S.orthogonalDecomposition.trans ((subspaceIsometry S T h).withLpProdCongr 2
    (subspaceIsometry Sᗮ Tᗮ (orthogonal_finrank_eq S T h)))).trans
      T.orthogonalDecomposition.symm

private theorem coordinateChange_apply_of_mem (S T : Submodule ℂ (ThreeWire d))
    (h : Module.finrank ℂ S = Module.finrank ℂ T) (x : S) :
    coordinateChange S T h x = (subspaceIsometry S T h x : ThreeWire d) := by
  simp [coordinateChange, S.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property]

theorem map_coordinateChange (S T : Submodule ℂ (ThreeWire d))
    (h : Module.finrank ℂ S = Module.finrank ℂ T) :
    S.map (coordinateChange S T h).toLinearEquiv.toLinearMap = T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change coordinateChange S T h (⟨y, hy⟩ : S) ∈ T
    rw [coordinateChange_apply_of_mem]
    exact (subspaceIsometry S T h ⟨y, hy⟩).property
  · intro hx
    let y := (subspaceIsometry S T h).symm ⟨x, hx⟩
    refine ⟨y, y.property, ?_⟩
    change coordinateChange S T h y = x
    rw [coordinateChange_apply_of_mem]
    exact congrArg Subtype.val ((subspaceIsometry S T h).apply_symm_apply ⟨x, hx⟩)

/-- Matrices and circuit configurations use the same three independent wire labels. -/
def threeWireConfigEquiv (d : ℕ) [NeZero d] : ThreeWireIndex d ≃ Config (Qudits (Fin 3) d) :=
  ((Equiv.refl (Fin d)).prodCongr ((ZMod.finEquiv d).symm.toEquiv.prodCongr
    (ZMod.finEquiv d).symm.toEquiv)).trans
    (((Equiv.refl (Fin d)).prodCongr (finTwoArrowEquiv (Fin d)).symm).trans
      (Fin.insertNthEquiv (fun _ : Fin 3 ↦ Fin d) 0))

/-- QICLean's universality and SWAP routing specialize to the three-wire endpoint. -/
theorem threeWire_unitary_adjacent (U : Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ)
    (hU : U ∈ unitaryGroup (ThreeWireIndex d) ℂ) :
    IsGateProduct (Geometry.graph (SimpleGraph.pathGraph 3))
      (2 * 3 * unitaryGateCount (Fin 3) (Qudits (Fin 3) d))
      (Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) U) := by
  have hU' := Matrix.reindex_mem_unitaryGroup (threeWireConfigEquiv d) U hU
  have hg := isGateProduct_sitesAndPairs 0 1 hU'
  simpa using hg.of_sitesAndPairs (by decide : 1 ≤ 1)

/-- The separator is a coordinate filter in the basis of an exactly routable unitary. -/
theorem exists_threeWire_adjacent_separator :
    ∃ U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d,
      (separatorSpace d).map U.toLinearEquiv.toLinearMap = coordinateTest d ∧
      IsGateProduct (Geometry.graph (SimpleGraph.pathGraph 3))
        (2 * 3 * unitaryGateCount (Fin 3) (Qudits (Fin 3) d))
        (Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
          (Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap)) := by
  have hrank : Module.finrank ℂ (separatorSpace d) = Module.finrank ℂ (coordinateTest d) :=
    separatorSpace_finrank.trans coordinateTest_finrank.symm
  let U := coordinateChange (separatorSpace d) (coordinateTest d) hrank
  refine ⟨U, map_coordinateChange _ _ hrank, threeWire_unitary_adjacent _ ?_⟩
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm]
  exact U.toMatrix_mem_unitaryGroup _ _

end PEPSProofs.GaugeGrouping

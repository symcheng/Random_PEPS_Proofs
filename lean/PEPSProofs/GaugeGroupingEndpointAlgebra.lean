import PEPSProofs.GaugeGroupingReferenceGaps
import PEPSProofs.GaugeGroupingEndpointWords
import QICLean.Algebra.MatrixToEuclidean

/-! The compiled track filters are the two endpoint maps of the separator proof. -/

open Matrix ManyBody
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

/-- Matrix of the separator unitary in its product coordinates. -/
noncomputable def separatorUnitaryMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ :=
  Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap

theorem separatorUnitaryMatrix_mem_unitaryGroup (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    separatorUnitaryMatrix U ∈ Matrix.unitaryGroup (ThreeWireIndex d) ℂ := by
  rw [separatorUnitaryMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm]
  exact U.toMatrix_mem_unitaryGroup _ _

/-- Both incoming virtual directions admit the native neighboring-gate compile. -/
theorem exists_separatorEndpointWords (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    ∃ (l r : ℕ) (g : Fin (l+1) → GateTileInstruction d) (q : Fin (r+1) → GateTileInstruction d),
      (∀ j, (g j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) ∧
      (∀ j, (q j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) ∧
      gateStripProduct (l+1) g = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
        (separatorUnitaryMatrix U) ∧
      gateStripProduct (r+1) q = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
        ((separatorUnitaryMatrix U).map star) := by
  have hU := separatorUnitaryMatrix_mem_unitaryGroup U
  have hV := Matrix.map_star_mem_unitaryGroup_iff.mpr hU
  obtain ⟨l,g,hg,hg'⟩ := exists_gateStripProduct_of_isGateProduct (threeWire_unitary_adjacent _ hU)
  obtain ⟨r,q,hq,hq'⟩ := exists_gateStripProduct_of_isGateProduct (threeWire_unitary_adjacent _ hV)
  exact ⟨l,r,g,q,hg,hq,hg',hq'⟩

/-- Matrices of the left and right filters before their physical digit embeddings. -/
noncomputable def leftEndpointMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ :=
  testMatrix (coordinateTest d) * separatorUnitaryMatrix U

noncomputable def rightEndpointMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ :=
  (separatorUnitaryMatrix U)ᴴ * testMatrix (coordinateTest d)ᗮ

theorem toEuclideanLin_leftEndpointMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    (leftEndpointMatrix U).toEuclideanLin = (leftTestEndpoint (coordinateTest d) U).toLinearMap := by
  rw [leftEndpointMatrix, Matrix.toLpLin_mul_same, testMatrix, LinearEquiv.apply_symm_apply,
    separatorUnitaryMatrix, LinearEquiv.apply_symm_apply]
  rfl

theorem toEuclideanLin_rightEndpointMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    (rightEndpointMatrix U).toEuclideanLin = (rightTestEndpoint (coordinateTest d) U).toLinearMap := by
  rw [rightEndpointMatrix, Matrix.toLpLin_mul_same, testMatrix, LinearEquiv.apply_symm_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, separatorUnitaryMatrix, LinearEquiv.apply_symm_apply]
  have h : U.toLinearEquiv.toLinearMap.adjoint = U.symm.toLinearEquiv.toLinearMap := by
    rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact congrArg ContinuousLinearMap.toLinearMap (LinearIsometryEquiv.adjoint_eq_symm U)
  rw [h]
  rfl

/-- The two finite endpoint matrices annihilate each other on coherent wires. -/
theorem endpointMatrices_mul_zero (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    leftEndpointMatrix U * rightEndpointMatrix U = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_leftEndpointMatrix, toEuclideanLin_rightEndpointMatrix, map_zero]
  exact congrArg ContinuousLinearMap.toLinearMap (testEndpoints_comp_zero (coordinateTest d) U)

/-- The three-wire response is the stated outer product in the endpoint coordinate basis. -/
theorem endpointMatrices_mul_outerProduct (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) (u v : ThreeWire d) :
    leftEndpointMatrix U * outerProduct u v * rightEndpointMatrix U =
      outerProduct (leftTestEndpoint (coordinateTest d) U u)
        ((rightTestEndpoint (coordinateTest d) U).adjoint v) := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, toEuclideanLin_leftEndpointMatrix,
    toEuclideanLin_rightEndpointMatrix, toEuclideanLin_outerProduct, toEuclideanLin_outerProduct]
  let C := leftTestEndpoint (coordinateTest d) U
  let B := rightTestEndpoint (coordinateTest d) U
  have h : (C.comp (InnerProductSpace.rankOne ℂ u v)).comp B =
      InnerProductSpace.rankOne ℂ (C u) (B.adjoint v) := by
    rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp]
  exact congrArg ContinuousLinearMap.toLinearMap h

end PEPSProofs.GaugeGrouping

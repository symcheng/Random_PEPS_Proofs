import PEPSProofs.GaugeGroupingCircuit

/-! The endpoint maps in the circuit basis and their rank-one response. -/

open scoped InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

/-- The left end applies the unitary followed by the coordinate filter. -/
noncomputable def leftTestEndpoint (T : Submodule ℂ (ThreeWire d))
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) : ThreeWire d →L[ℂ] ThreeWire d :=
  T.starProjection.comp (U : ThreeWire d →L[ℂ] ThreeWire d)

/-- The right end applies the complementary coordinate filter followed by the inverse unitary. -/
noncomputable def rightTestEndpoint (T : Submodule ℂ (ThreeWire d))
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) : ThreeWire d →L[ℂ] ThreeWire d :=
  (U.symm : ThreeWire d →L[ℂ] ThreeWire d).comp Tᗮ.starProjection

theorem testEndpoints_comp_zero (T : Submodule ℂ (ThreeWire d))
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) :
    (leftTestEndpoint T U).comp (rightTestEndpoint T U) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change T.starProjection (U (U.symm (Tᗮ.starProjection x))) = 0
  rw [U.apply_symm_apply]
  rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
  exact T.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ _)

private theorem norm_map_starProjection (S T : Submodule ℂ (ThreeWire d))
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (h : S.map U.toLinearEquiv.toLinearMap = T) (x : ThreeWire d) :
    ‖T.starProjection (U x)‖ = ‖S.starProjection x‖ := by
  have hp := U.toLinearIsometry.map_starProjection S x
  change U (S.starProjection x) = (S.map U.toLinearEquiv.toLinearMap).starProjection (U x) at hp
  rw [← U.norm_map (S.starProjection x), hp]
  congr 1
  exact congrArg (fun P : Submodule ℂ (ThreeWire d) ↦ P.starProjection (U x)) h.symm

theorem norm_testEndpoints_rankOne (S T : Submodule ℂ (ThreeWire d))
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (h : S.map U.toLinearEquiv.toLinearMap = T) (x y : ThreeWire d) :
    ‖((leftTestEndpoint T U).comp (InnerProductSpace.rankOne ℂ x y)).comp
      (rightTestEndpoint T U)‖ =
      ‖S.starProjection x‖ * ‖Sᗮ.starProjection y‖ := by
  have hOrth : Sᗮ.map U.toLinearEquiv.toLinearMap = Tᗮ := by
    rw [Submodule.map_orthogonal_equiv, h]
  have hAdj : (rightTestEndpoint T U).adjoint =
      Tᗮ.starProjection.comp (U : ThreeWire d →L[ℂ] ThreeWire d) := by
    have hP : Tᗮ.starProjection.adjoint = Tᗮ.starProjection := isSelfAdjoint_starProjection Tᗮ
    rw [rightTestEndpoint, ContinuousLinearMap.adjoint_comp, hP,
      LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, InnerProductSpace.norm_rankOne,
    hAdj]
  change ‖T.starProjection (U x)‖ * ‖Tᗮ.starProjection (U y)‖ = _
  rw [norm_map_starProjection S T U h, norm_map_starProjection Sᗮ Tᗮ U hOrth]

end PEPSProofs.GaugeGrouping

import PEPSProofs.GaugeGroupingEndpoints
import PEPSProofs.GaugeGroupingBoundaryIsometry

/-! The unperturbed boundary and central circuit maps share a uniform singular-value gap. -/

open scoped BigOperators Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

/-- Vectorization of an outer product, with separate physical coordinate records for ket and bra. -/
def referenceOutputVector (u v : ThreeWire d) :
    EuclideanSpace ℂ (ThreeWireIndex d × ThreeWireIndex d) :=
  WithLp.toLp 2 fun ij ↦ u ij.1 * star (v ij.2)

theorem norm_referenceOutputVector (u v : ThreeWire d) :
    ‖referenceOutputVector u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun _ : ThreeWireIndex d × ThreeWireIndex d ↦ ℂ),
    Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2 (fun _ : ThreeWireIndex d ↦ ℂ),
    PiLp.norm_sq_eq_of_L2 (fun _ : ThreeWireIndex d ↦ ℂ)]
  simp only [referenceOutputVector, norm_mul, norm_star, mul_pow]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Recorded central output for any rank-one insertion with left and right vectors. -/
noncomputable def referenceEndpointOutput (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (u v : ThreeWire d) : EuclideanSpace ℂ (ThreeWireIndex d × ThreeWireIndex d) :=
  referenceOutputVector (leftTestEndpoint (coordinateTest d) U u)
    ((rightTestEndpoint (coordinateTest d) U).adjoint v)

theorem norm_referenceEndpointOutput (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (hU : (separatorSpace d).map U.toLinearEquiv.toLinearMap = coordinateTest d)
    (u v : ThreeWire d) :
    ‖referenceEndpointOutput U u v‖ =
      ‖(separatorSpace d).starProjection u‖ * ‖(separatorSpace d)ᗮ.starProjection v‖ := by
  rw [referenceEndpointOutput, norm_referenceOutputVector,
    ← InnerProductSpace.norm_rankOne (𝕜 := ℂ), ← InnerProductSpace.rankOne_comp,
    ← InnerProductSpace.comp_rankOne]
  exact norm_testEndpoints_rankOne _ _ U hU u v

/-- Every normalized product rank-one tuple has a common reference lower bound,
even after recording an arbitrary number of boundary legs in separate digit paths. -/
theorem exists_referenceDigitBoundary_gap (hd : 2 ≤ d) :
    ∃ (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) (γ : ℝ), 0 < γ ∧
      (leftTestEndpoint (coordinateTest d) U).comp (rightTestEndpoint (coordinateTest d) U) = 0 ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] {p : ℕ} (hp : 2 ≤ p)
        (x x' : EuclideanSpace ℂ (Fin d)) (y y' z z' : EuclideanSpace ℂ (ZMod d)),
        ‖x‖ = 1 → ‖x'‖ = 1 → ‖y‖ = 1 → ‖y'‖ = 1 → ‖z‖ = 1 → ‖z'‖ = 1 →
        ∀ b : (E → Fin d) → ℂ, γ ^ 2 * ‖WithLp.toLp 2 b‖ ≤
          ‖WithLp.toLp 2 (boundaryRecordMap (boundaryDigitsMatrix E hp)
            (referenceEndpointOutput U (threeProduct x y z) (threeProduct x' y' z')) *ᵥ b)‖ := by
  obtain ⟨U, hU, _⟩ := exists_threeWire_adjacent_separator (d := d)
  obtain ⟨γ, hγ, h⟩ := exists_separatorProjection_gap hd
  refine ⟨U, γ, hγ, testEndpoints_comp_zero _ _, ?_⟩
  intro E _ _ p hp x x' y y' z z' hx hx' hy hy' hz hz' b
  rw [norm_boundaryRecordMap_mulVec _ (boundaryDigitsMatrix_isIsometry E hp),
    norm_referenceEndpointOutput U hU, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h _ _ _ hx hy hz).1
    (h _ _ _ hx' hy' hz').2 hγ.le (norm_nonneg _)) (norm_nonneg _)

end PEPSProofs.GaugeGrouping

import PEPSProofs.GaugeGroupingNormalizedDirections

/-! Three normalized inserted matrices, reindexed into the separator's product coordinates. -/

open Matrix ManyBody
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

private abbrev Tracks (d : ℕ) := Fin 3 → Fin d

/-- Multiplication of the three independent inserted matrix entries. -/
def trackMatrixProduct (K : Fin 3 → Matrix (Fin d) (Fin d) ℂ) : Matrix (Tracks d) (Tracks d) ℂ :=
  fun y x ↦ ∏ i, K i (y i) (x i)

omit [NeZero d] in
theorem trackMatrixProduct_one : trackMatrixProduct (d := d) (fun _ ↦ 1) = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp [trackMatrixProduct]
  · have h' : ∃ i : Fin 3, y i ≠ x i := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    obtain ⟨j,hj⟩ := h'
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (show (1 : Matrix (Fin d) (Fin d) ℂ) (y j) (x j) = 0 from Matrix.one_apply_ne hj)

private theorem threeWireConfigEquiv_coordinates (x : ThreeWireIndex d) :
    threeWireConfigEquiv d x 0 = x.1 ∧
      threeWireConfigEquiv d x 1 = (ZMod.finEquiv d).symm x.2.1 ∧
      threeWireConfigEquiv d x 2 = (ZMod.finEquiv d).symm x.2.2 := by
  simp only [threeWireConfigEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Fin.insertNthEquiv_zero]
  exact ⟨rfl,rfl,rfl⟩

private noncomputable def asZmodDirection (u : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (ZMod d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((ZMod.finEquiv d).toEquiv) u

private theorem asZmodDirection_norm (u : EuclideanSpace ℂ (Fin d)) :
    ‖asZmodDirection u‖ = ‖u‖ := LinearIsometryEquiv.norm_map _ _

/-- The transpose, needed at the opposite end of the physical strip, remains a product
outer product with each of its six directions having its original norm. -/
theorem trackMatrixProduct_transpose_outerProduct (u v : Fin 3 → EuclideanSpace ℂ (Fin d)) :
    Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
      (trackMatrixProduct (fun i ↦ outerProduct (u i) (v i)))ᵀ =
    outerProduct
      (threeProduct (conjugateDirection (v 0)) (asZmodDirection (conjugateDirection (v 1)))
        (asZmodDirection (conjugateDirection (v 2))))
      (threeProduct (conjugateDirection (u 0)) (asZmodDirection (conjugateDirection (u 1)))
        (asZmodDirection (conjugateDirection (u 2)))) := by
  classical
  ext x y
  obtain ⟨hx₀,hx₁,hx₂⟩ := threeWireConfigEquiv_coordinates x
  obtain ⟨hy₀,hy₁,hy₂⟩ := threeWireConfigEquiv_coordinates y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply,
    trackMatrixProduct, Fin.prod_univ_three, outerProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    hx₀,hx₁,hx₂,hy₀,hy₁,hy₂, threeProduct, conjugateDirection, asZmodDirection,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']
  ring

/-- The exact separator gap is a Frobenius gap in the finite track basis. -/
theorem exists_trackRankOneEndpointGap (hd : 2 ≤ d) :
    ∃ (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) (γ : ℝ), 0 < γ ∧
    ∀ u v : Fin 3 → EuclideanSpace ℂ (Fin d), (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
      γ^2 ≤ ‖leftEndpointMatrix U *
        Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
          (trackMatrixProduct (fun i ↦ outerProduct (u i) (v i)))ᵀ *
        rightEndpointMatrix U‖ := by
  obtain ⟨U,hU,_⟩ := exists_threeWire_adjacent_separator (d := d)
  obtain ⟨γ,hγ,hsep⟩ := exists_separatorProjection_gap hd
  refine ⟨U,γ,hγ,fun u v hu hv ↦ ?_⟩
  rw [trackMatrixProduct_transpose_outerProduct, endpointMatrices_mul_outerProduct, norm_outerProduct]
  have hk := (hsep (conjugateDirection (v 0)) (asZmodDirection (conjugateDirection (v 1)))
    (asZmodDirection (conjugateDirection (v 2))) (by rw [norm_conjugateDirection, hv])
    (by rw [asZmodDirection_norm,norm_conjugateDirection,hv])
    (by rw [asZmodDirection_norm,norm_conjugateDirection,hv])).1
  have hb := (hsep (conjugateDirection (u 0)) (asZmodDirection (conjugateDirection (u 1)))
    (asZmodDirection (conjugateDirection (u 2))) (by rw [norm_conjugateDirection, hu])
    (by rw [asZmodDirection_norm,norm_conjugateDirection,hu])
    (by rw [asZmodDirection_norm,norm_conjugateDirection,hu])).2
  have hprod := mul_le_mul hk hb hγ.le (norm_nonneg _)
  rw [sq]
  have he := norm_referenceEndpointOutput U hU
    (threeProduct (conjugateDirection (v 0)) (asZmodDirection (conjugateDirection (v 1)))
      (asZmodDirection (conjugateDirection (v 2))))
    (threeProduct (conjugateDirection (u 0)) (asZmodDirection (conjugateDirection (u 1)))
      (asZmodDirection (conjugateDirection (u 2))))
  rw [referenceEndpointOutput,norm_referenceOutputVector] at he
  exact hprod.trans_eq he.symm

end PEPSProofs.GaugeGrouping

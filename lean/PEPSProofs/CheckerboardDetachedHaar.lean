import PEPSProofs.FrontierHaarBoundary

/-! Sharp single-endpoint Haar cost for a detached normalized state.
Keep the squared trace term in the Haar identity. -/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierHaar

variable {D : ℕ}

theorem checkerboard_single_energy (e : Endpoint D) (A : BoundaryMatrix [e])
    (u : unitaryGroup (Fin e.Dim) ℂ) (t : Unit) :
    let a := (Equiv.prodUnique (Fin e.Dim) Unit).symm
    boundaryEnergy [e] A (u, t) =
      ∑ j, ‖(A.submatrix a a * e.rotated j u).trace‖ ^ 2 := by
  intro a
  change (∑ j, ‖(readEndpoint A (e.rotated j u) : Matrix Unit Unit ℂ)‖ ^ 2) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_unique]
  rfl

theorem checkerboard_single_haar (e : Endpoint D) (A : BoundaryMatrix [e])
    (hA : A.PosSemidef) (ht : A.trace = 1) :
    (∫ u, boundaryEnergy [e] A u ∂boundaryHaar [e]) ≤ e.factor * (1 - 1 / (e.Dim : ℝ)) := by
  let a := (Equiv.prodUnique (Fin e.Dim) Unit).symm
  let N := A.submatrix a a
  let f := fun u : unitaryGroup (Fin e.Dim) ℂ ↦ ∑ j, ‖(N * e.rotated j u).trace‖ ^ 2
  have hN : N.trace = 1 := (Matrix.trace_submatrix_equiv a A).trans ht
  have hsq := frobenius_sq_le_one_of_density N (hA.submatrix a) hN
  have he : (∫ u, boundaryEnergy [e] A u ∂boundaryHaar [e]) =
      ∫ u, f u ∂unitaryHaar (Fin e.Dim) := by
    let ν : Measure Unit := Measure.dirac ()
    change (∫ q, boundaryEnergy [e] A (q.1, q.2) ∂(unitaryHaar (Fin e.Dim)).prod ν) = _
    simp_rw [checkerboard_single_energy]
    simpa only [ν, probReal_univ, one_smul] using
      (integral_fun_fst (μ := unitaryHaar (Fin e.Dim)) (ν := ν) f)
  have hH : (∫ u, f u ∂unitaryHaar (Fin e.Dim)) =
      e.factor * (‖N‖ ^ 2 - ‖N.trace‖ ^ 2 / (e.Dim : ℝ)) := by
    simpa only [f, Endpoint.rotated, Endpoint.factor, Fintype.card_fin, Nat.cast_pow] using
      haar_spectator_coordinate_sum e.dim_gt_one N e.observable e.hermitian e.traceless e.normalized
  rw [he, hH, hN, norm_one, one_pow]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hsq le_rfl) e.factor_nonneg

/-- For a single endpoint the Haar average keeps the full trace correction,
even when the weight depends on the state. Rotations need only realize the
observable almost everywhere. -/
theorem checkerboard_weighted_single_haar {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (es : List (Endpoint D)) (e : Endpoint D)
    (hes : es = [e]) (σ : Ω → BoundaryMatrix es) (w f : Ω → ℝ)
    (hσ : Measurable σ) (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    (hi : Integrable w μ) (hf : Integrable f μ)
    (hd : ∀ᵐ z ∂μ, (σ z).PosSemidef ∧ (σ z).trace = 1)
    (hr : ∀ u : BoundarySample es, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧
      ∀ᵐ z ∂μ, w z * boundaryEnergy es (σ z) u = f (R z)) :
    (∫ z, f z ∂μ) ≤ e.factor * (1 - 1 / (e.Dim : ℝ)) * ∫ z, w z ∂μ := by
  subst es
  let C := e.factor * (1 - 1 / (e.Dim : ℝ))
  let ν := boundaryHaar [e]
  let F := fun q : Ω × BoundarySample [e] ↦ w q.1 * boundaryEnergy [e] (σ q.1) q.2
  have hJ : Integrable F (μ.prod ν) :=
    (integral_weighted_boundaryEnergy_le [e] σ w hσ hw hw₀ hi
      (hd.mono fun _ h ↦ h.1) (hd.mono fun _ h ↦ h.2)).1
  have hfixed (u : BoundarySample [e]) : (∫ z, F (z, u) ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, hEq⟩ := hr u
    have hm := integral_map (μ := μ) hR.measurable.aemeasurable (f := f)
      (by rw [hR.map_eq]; exact hf.aestronglyMeasurable)
    rw [hR.map_eq] at hm
    exact (integral_congr_ae hEq).trans hm.symm
  have he : (∫ q, F q ∂μ.prod ν) = ∫ z, f z ∂μ := by
    rw [integral_prod_symm _ hJ]
    simp only [hfixed, integral_const, ν, probReal_univ, one_smul]
  rw [← he, integral_prod _ hJ, ← integral_const_mul]
  apply integral_mono_ae hJ.integral_prod_left (hi.const_mul C)
  filter_upwards [hd] with z hz
  change (∫ u, w z * boundaryEnergy [e] (σ z) u ∂ν) ≤ C * w z
  rw [integral_const_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (checkerboard_single_haar e _ hz.1 hz.2) (hw₀ z)

end PEPSProofs.ReadoutBorn

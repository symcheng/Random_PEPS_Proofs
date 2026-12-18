import PEPSProofs.ReadoutCavityMoment

/-! Exact Gaussian reindexing and the two inverse moment charges once a
closed virtual block is written as the identity on the cavity. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

def reindexSample {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    Sample I ≃ₗᵢ[ℝ] Sample J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (e.prodCongr (Equiv.refl (Fin 2)))

theorem reindexSample_measurePreserving {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    MeasurePreserving (reindexSample e) (law I) (law J) :=
  ⟨(reindexSample e).continuous.measurable, stdGaussian_map _⟩

theorem coordinate_reindexSample {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : Sample I) (j : J) : coordinate j (reindexSample e x) = coordinate (e.symm j) x := by
  simp only [coordinate_apply, reindexSample, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft']
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {d p : ℕ}

private def physicalLastIndex : (Fin p × (Fin d × I)) ≃ Fin (Fintype.card (Fin d × I)) × Fin p :=
  (Equiv.prodComm (Fin p) (Fin d × I)).trans ((Fintype.equivFin _).prodCongr (Equiv.refl _))

/-- Extract the actual array of closed legs and open input labels at a single
physical row. The array is just a coordinate slice of the original draw. -/
def closedRowBlock (s : Fin p) (x : Sample (Fin p × (Fin d × I))) : Sample (Fin d × I) :=
  reindexSample (Fintype.equivFin (Fin d × I)).symm (gaussianArrayColumns (reindexSample physicalLastIndex x) s)

omit [DecidableEq I] in
theorem closedRowBlock_measurePreserving (s : Fin p) :
    MeasurePreserving (closedRowBlock (I := I) (d := d) s) (law (Fin p × (Fin d × I))) (law (Fin d × I)) := by
  let n := Fintype.card (Fin d × I)
  have he : MeasurePreserving (fun x : Fin p → Sample (Fin n) ↦ x s)
      (gaussianColumnsLaw (Fin p) n) (law (Fin n)) := measurePreserving_eval _ s
  exact (reindexSample_measurePreserving (Fintype.equivFin (Fin d × I)).symm).comp
    (he.comp ((gaussianArrayColumns_measurePreserving n).comp (reindexSample_measurePreserving physicalLastIndex)))

omit [DecidableEq I] in
theorem coordinate_closedRowBlock (s : Fin p) (x : Sample (Fin p × (Fin d × I))) (k : Fin d × I) :
    coordinate k (closedRowBlock s x) = coordinate (s, k) x := by
  have h_col : coordinate ((Fintype.equivFin (Fin d × I)) k)
      (gaussianArrayColumns (reindexSample physicalLastIndex x) s) =
      coordinate ((Fintype.equivFin (Fin d × I)) k, s) (reindexSample physicalLastIndex x) := by
    simp only [coordinate_apply, gaussianArrayColumns]
  rw [closedRowBlock, coordinate_reindexSample, Equiv.symm_symm, h_col, coordinate_reindexSample]
  simp [physicalLastIndex]

/-- Insertion with one physical effect and a maximally mixed closed block. -/
def closedWeightedProbe (τ : Matrix I I ℂ) (w : Fin p → ℝ) (x : Sample (Fin p × (Fin d × I))) : ℝ :=
  ∑ s, w s * gaussianProbeTrace τ (closedRowBlock s x)

/-- Inverse fourth moment at a mixed insertion. Every physical weight is
allowed as long as the effect has trace one. -/
theorem closedWeightedProbe_inverse_fourth (hd : 4 < d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef)
    (h_trace : τ.trace = 1) (w : Fin p → ℝ) (hw : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1) :
    Integrable (fun x ↦ (closedWeightedProbe (d := d) τ w x ^ 4)⁻¹) (law (Fin p × (Fin d × I))) ∧
      (∫ x, (closedWeightedProbe (d := d) τ w x ^ 4)⁻¹ ∂law (Fin p × (Fin d × I))) ≤ inverseFourth d := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let eigen := hτ.isHermitian.eigenvalues
  let μ := law (Fin p × (Fin d × I))
  have hD : (U : Matrix I I ℂ)ᴴ * τ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (eigen i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have h_sum : ∑ i, eigen i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [h_trace, Complex.re_sum, eigen] using h.symm
  let Y (j : Fin p × I) (x : Sample (Fin p × (Fin d × I))) :=
    gaussianArrayColumns (gaussianRotateRows d U (closedRowBlock j.1 x)) j.2
  have h_Y (j : Fin p × I) : MeasurePreserving (Y j) μ (law (Fin d)) := by
    have he : MeasurePreserving (fun x : I → Sample (Fin d) ↦ x j.2) (gaussianColumnsLaw I d) (law (Fin d)) :=
      measurePreserving_eval _ _
    exact he.comp ((gaussianArrayColumns_measurePreserving d).comp
      ((gaussianRotateRows_measurePreserving d U).comp (closedRowBlock_measurePreserving j.1)))
  let v (j : Fin p × I) := w j.1 * eigen j.2
  have hv (j : Fin p × I) : 0 ≤ v j := mul_nonneg (hw _) (hτ.eigenvalues_nonneg _)
  have hv_sum : ∑ j, v j = 1 := by
    simp only [v, Fintype.sum_prod_type, ← Finset.mul_sum, h_sum, mul_one, hw_sum]
  have h_probe (x : Sample (Fin p × (Fin d × I))) (s : Fin p) :
      gaussianProbeTrace τ (closedRowBlock s x) = ∑ i, eigen i * gaussianColumnMean (Y (s, i) x) := by
    rw [← gaussianProbeTrace_conjugate U τ (closedRowBlock s x), hD, gaussianProbeTrace_diagonal]
    rfl
  have h_eq (x : Sample (Fin p × (Fin d × I))) : closedWeightedProbe τ w x = ∑ j, v j * gaussianColumnMean (Y j x) := by
    simp only [closedWeightedProbe, h_probe, Fintype.sum_prod_type, v, Finset.mul_sum, mul_assoc]
  rw [inverseFourth_eq _ (by exact_mod_cast hd)]
  simpa only [h_eq] using gaussianColumn_mixture_inverse_fourth μ v hd Y hv hv_sum h_Y

private def mergedClosedIndex : (Fin p × (Fin d × I)) ≃ Fin (p * d) × I :=
  (Equiv.prodAssoc (Fin p) (Fin d) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))

/-- The fully traced insertion merges all physical and closed virtual rows
of that same sample before computing the normalized probe. -/
def closedTracedProbe (τ : Matrix I I ℂ) (x : Sample (Fin p × (Fin d × I))) : ℝ :=
  gaussianProbeTrace τ (reindexSample mergedClosedIndex x)

omit [DecidableEq I] in
/-- Merging the closed and physical rows gives the uniform physical-weight
insertion pointwise on the same Gaussian sample. -/
theorem closedTracedProbe_eq_closedWeightedProbe (τ : Matrix I I ℂ)
    (x : Sample (Fin p × (Fin d × I))) :
    closedTracedProbe τ x = closedWeightedProbe τ (fun _ ↦ (p : ℝ)⁻¹) x := by
  have h_entry (i j : I) :
      gaussianProbeMatrix (reindexSample mergedClosedIndex x) i j =
        (p : ℂ)⁻¹ * ∑ s : Fin p, gaussianProbeMatrix (closedRowBlock s x) i j := by
    simp only [gaussianProbeMatrix_apply, gaussianSiteEntry]
    have h_row : (∑ k : Fin (p * d),
        coordinate (k, i) (reindexSample mergedClosedIndex x) * conj (coordinate (k, j) (reindexSample mergedClosedIndex x))) =
        ∑ sk : Fin p × Fin d, coordinate (sk.1, (sk.2, i)) x * conj (coordinate (sk.1, (sk.2, j)) x) := by
      rw [← finProdFinEquiv.sum_comp]
      simp [coordinate_reindexSample, mergedClosedIndex]
    rw [h_row, Fintype.sum_prod_type]
    simp only [coordinate_closedRowBlock, Nat.cast_mul, mul_inv_rev, ← Finset.mul_sum]
    ring
  have hM : gaussianProbeMatrix (reindexSample mergedClosedIndex x) =
      (p : ℂ)⁻¹ • ∑ s : Fin p, gaussianProbeMatrix (closedRowBlock s x) := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h_entry i j
  simp only [closedTracedProbe, gaussianProbeTrace, hM, Matrix.mul_smul,
    Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.re_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, closedWeightedProbe]

theorem closedTracedProbe_inverse_fourth (hd : 4 < p * d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef)
    (h_trace : τ.trace = 1) :
    Integrable (fun x ↦ (closedTracedProbe (d := d) (p := p) τ x ^ 4)⁻¹) (law (Fin p × (Fin d × I))) ∧
      (∫ x, (closedTracedProbe (d := d) (p := p) τ x ^ 4)⁻¹ ∂law (Fin p × (Fin d × I))) ≤
        inverseFourth (p * d : ℕ) := by
  have hr := reindexSample_measurePreserving (mergedClosedIndex (d := d) (p := p) (I := I))
  have hm : Measurable (fun x : Sample (Fin (p * d) × I) ↦ (gaussianProbeTrace τ x ^ 4)⁻¹) :=
    ((measurable_gaussianProbeTrace τ).pow_const 4).inv
  have hb := gaussianProbeTrace_inverse_fourth hd τ hτ h_trace
  constructor
  · exact (hr.integrable_comp hm.aestronglyMeasurable).mpr hb.1
  · unfold closedTracedProbe
    rw [← integral_map hr.aemeasurable hm.aestronglyMeasurable, hr.map_eq]
    exact hb.2

end PEPSProofs.ReadoutBorn

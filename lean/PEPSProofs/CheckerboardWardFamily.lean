import PEPSProofs.CheckerboardWardSlice

/-! Average a finite family against the same tilted denominator.
The number of probes can depend on the fixed exterior. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J Ω : Type*} {p : ℕ} [Fintype I] [Fintype J] [DecidableEq I] [MeasurableSpace Ω]
  {ν : Measure Ω}

theorem cbWard_integral_family (hp : 1 < p) (s : Fin p) (T F : Matrix I I ℂ)
    (hT : T.PosSemidef) (hF : F.PosSemidef) (ht : T.trace = 1) (hf : F.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool)
    (ρ : Ω → Sample (Fin 6 × (I × Fin p))) (hρ : MeasurePreserving ρ ν (law _))
    (C : J → CbWardProbe (I × Fin p)) (hc : ∀ j, cbWardAdmissible keep (C j))
    {budget : ℝ} (hb : (∑ j, cbWardSize (C j)) ≤ budget) (f : Ω → ℝ)
    (heq : ∀ᵐ z ∂ν, f z = ∑ j, cbWardSignal (C j) (ρ z) *
      (checkerboardGaussianRayReadout (fun q : Fin 6 × (I × Fin p) ↦
        cbWardSpectrum s T F hT hF hθ q.2) (ρ z) ^ 2)⁻¹) :
    Integrable f ν ∧ cbWardProbeExpansion s T F hθ keep budget (∫ z, f z ∂ν) := by
  let u := cbWardSpectrum s T F hT hF hθ
  let g (j : J) (a : Sample (Fin 6 × (I × Fin p))) := cbWardSignal (C j) a *
    (checkerboardGaussianRayReadout (fun q : Fin 6 × (I × Fin p) ↦ u q.2) a ^ 2)⁻¹
  have hu (i) : 0 ≤ u i := by
    let hB := checkerboardRootRayBlocks_posSemidef s T F T hT hF hT hθ.1
      (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 6⁻¹) ((hB i.2).eigenvalues_nonneg i.1)
  have hi (j) : Integrable (g j) (law _) :=
    (cbWard_probe_six u hu (cbWard_spectral_trace s T F hT hF ht hf hθ)
      (cbWard_spectral_purity s T F hT hF hθ) (cbWard_block_subhalf hp s T F hT hF ht hf hθ)
      keep (C j) (hc j)).1
  have hr (j) : Integrable (fun z ↦ g j (ρ z)) ν := hρ.integrable_comp_of_integrable (hi j)
  have he : f =ᵐ[ν] fun z ↦ ∑ j, g j (ρ z) := heq
  refine ⟨(integrable_finsetSum _ fun j _ ↦ hr j).congr he.symm, ?_⟩
  intro _ _ _ _
  let e := (Fintype.equivFin J).symm
  refine ⟨_, fun i ↦ C (e i), fun i ↦ hc _, ?_, ?_⟩
  · exact (e.sum_comp (fun j ↦ cbWardSize (C j))).trans_le hb
  rw [integral_congr_ae he, integral_finsetSum _ (fun j _ ↦ hr j),
    e.sum_comp (fun j ↦ cbWardProbeMean u (C j))]
  apply le_of_eq
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hM : AEStronglyMeasurable (g j) (Measure.map ρ ν) := by
    rw [hρ.map_eq]
    exact (hi j).aestronglyMeasurable
  have hm := integral_map hρ.measurable.aemeasurable hM
  rw [hρ.map_eq] at hm
  exact hm.symm

def cbWardOnRows {k : ℕ} (s : Fin p) (T F : Matrix I I ℂ) (θ b : ℝ)
    (H : J → Matrix (Fin k) (Fin k) ℂ) (A : J → Matrix I I ℂ)
    (g : Sample (Fin p × (Fin k × I))) :=
  b * (∑ j, Complex.normSq (deletionRowOutput (A j) (closedRowBlock s g) * H j).trace) *
    ((∑ u, gaussianProbeTrace (checkerboardRootRayBlocks s T F T θ (1 - θ) 0 u)
      (closedRowBlock u g)) ^ 2)⁻¹

theorem cbWard_family_on_rows (hp : 1 < p) {k : ℕ} (hk : k = 6) (s : Fin p) (T F : Matrix I I ℂ)
    (hT : T.PosSemidef) (hF : F.PosSemidef) (ht : T.trace = 1) (hf : F.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool)
    {b : ℝ} (hb : 0 ≤ b) (H : J → Matrix (Fin k) (Fin k) ℂ) (A : J → Matrix I I ℂ)
    (htr : ∀ j, if keep then (H j).trace = 0 else (A j).trace = 0)
    {budget : ℝ} (hsize : b * (∑ j, ‖H j‖ ^ 2 * ‖A j‖ ^ 2 / 36) ≤ budget)
    (R : Ω → Sample (Fin p × (Fin k × I))) (hR : MeasurePreserving R ν (law _))
    (f : Ω → ℝ) (heq : ∀ᵐ z ∂ν, f z = cbWardOnRows s T F θ b H A (R z)) :
    Integrable f ν ∧ cbWardProbeExpansion s T F hθ keep budget (∫ z, f z ∂ν) := by
  subst k
  let B := checkerboardRootRayBlocks s T F T θ (1 - θ) 0
  let hB := checkerboardRootRayBlocks_posSemidef s T F T hT hF hT hθ.1
    (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
  let U (u) := (hB u).isHermitian.eigenvectorUnitary
  let C (j) := cbWardSliceProbe s U (Real.sqrt b • H j) (A j)
  have h := checkerboardRootRay_rotate (k := 6) B hB
  refine cbWard_integral_family hp s T F hT hF ht hf hθ keep _ (h.1.comp hR) C
    (fun j ↦ cbWard_slice_admissible s U (H j) (A j) b keep (htr j)) ?_ f ?_
  · simpa only [C, cbWard_slice_size _ _ _ _ hb, ← Finset.mul_sum] using hsize
  filter_upwards [heq] with z hz
  rw [hz, cbWardOnRows, h.2.2 (R z), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change b * _ * _ = cbWardSignal (C j) (checkerboardRootRotation 6 U (R z)) * _
  dsimp only [C]
  rw [cbWardSignal, cbWard_slice_probe, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hb]
  rfl

end PEPSProofs.ReadoutBorn

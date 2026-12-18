import PEPSProofs.CheckerboardWardJointGram
import PEPSProofs.CheckerboardWardRay

/-! The two probe classes for fd:eq:checker6jointgram. Centering on
the six repeated rows kills the tilted trace at every angle. General
traceless probes use the joint Gram inequality instead. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {I : Type*} [Fintype I]

abbrev CbWardProbe (I : Type*) := (Fin 6 × I) × (Fin 6 × I) → ℂ

def cbWardAdmissible (keep : Bool) (C : CbWardProbe I) : Prop :=
  if keep then ∀ i, ∑ r, C ((r, i), (r, i)) = 0
  else ∑ q, C (q, q) = 0

theorem cbWard_probe_trace (keep : Bool) (C : CbWardProbe I) (hc : cbWardAdmissible keep C) :
    ∑ q, C (q, q) = 0 := by
  cases keep
  · exact hc
  change ∀ i, ∑ r, C ((r, i), (r, i)) = 0 at hc
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_eq_zero fun i _ ↦ hc i

theorem cbWard_row_gram (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (C : CbWardProbe I)
    (hc : cbWardAdmissible true C) {t : ℝ} (ht : 0 ≤ t) :
    cbWardGram (cbWardDeficit (fun q : Fin 6 × I ↦ u q.2) t) C ≤ cbWardSize C := by
  let e := fun q : Fin 6 × I ↦ u q.2
  let d := cbWardDeficit e t
  change ∀ i, ∑ r, C ((r, i), (r, i)) = 0 at hc
  have hv : (∑ q, (↑(1 - d q) : ℂ) * C (q, q)) = 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (∑ r, (↑(1 - cbWardDeficit u t i) : ℂ) * C ((r, i), (r, i))) = 0
    rw [← Finset.mul_sum, hc, mul_zero]
  have hd (i) := cbWard_deficit_range e (fun q ↦ hu q.2) ht i
  change cbWardGram d C ≤ _
  rw [cbWardGram, hv, map_zero, add_zero]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_left (Complex.normSq_nonneg _) ?_
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (hd a.2).2) (sub_le_self _ (hd a.1).1)).trans
    (sub_le_self _ (hd a.2).1)

theorem cbWard_probe_six (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ q : Fin 6 × I, u q.2 = 1)
    {P : ℝ} (hP : ∑ q : Fin 6 × I, u q.2 ^ 2 = P) (hp : P < 1 / 2)
    (keep : Bool) (C : CbWardProbe I) (hc : cbWardAdmissible keep C) :
    let Y := checkerboardGaussianRayReadout (fun q : Fin 6 × I ↦ u q.2)
    let w := fun g ↦ (Y g ^ 2)⁻¹
    Integrable (fun g ↦ cbWardSignal C g * w g) (law (Fin 6 × I)) ∧
    (∫ g, cbWardSignal C g * w g ∂law (Fin 6 × I)) ≤
      (1 + cbWardCorrection keep * P / (1 + P)) * cbWardSize C * ∫ g, w g ∂law (Fin 6 × I) := by
  intro Y w
  obtain ⟨hi, h⟩ := cbWard_joint_six u hu hs hP C (cbWard_probe_trace keep C hc)
  refine ⟨hi, ?_⟩
  cases keep
  · exact h
  simp only [cbWardCorrection, ite_true, zero_mul, zero_div, add_zero, one_mul]
  let e := fun q : Fin 6 × I ↦ u q.2
  have he (q) : 0 ≤ e q := hu _
  have hn : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hw : Integrable w (law (Fin 6 × I)) := (cbWard_inverse_second e he hs hP hp).2.1
  have hw₀ : 0 ≤ᵐ[law (Fin 6 × I)] w := ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hi₀ : 0 ≤ᵐ[law (Fin 6 × I)] (fun g ↦ cbWardSignal C g * w g) :=
    hw₀.mono fun _ hg ↦ mul_nonneg (Complex.normSq_nonneg _) hg
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn (integral_nonneg_of_ae hw₀))).mp
  rw [ENNReal.ofReal_mul hn, ofReal_integral_eq_lintegral_ofReal hi hi₀,
    ofReal_integral_eq_lintegral_ofReal hw hw₀, cbWard_transform_signal e he hs,
    cbWard_transform_bare e he hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (mem_Ioi.mp ht).le
  rw [← ENNReal.ofReal_mul hn, mul_comm (cbWardSize C)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (cbWard_row_gram u hu C hc ht') (cbWard_density_nonneg e he ht').1)

variable {p : ℕ}

def cbWardSpectrum [DecidableEq I] (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (q : I × Fin p) :=
  let hB := checkerboardRootRayBlocks_posSemidef s T U T hT hU hT hθ.1
    (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
  (6 : ℝ)⁻¹ * (hB q.2).isHermitian.eigenvalues q.1

def cbWardProbeMean (u : I → ℝ) (C : CbWardProbe I) :=
  ∫ g, cbWardSignal C g * (checkerboardGaussianRayReadout (fun q : Fin 6 × I ↦ u q.2) g ^ 2)⁻¹
    ∂law (Fin 6 × I)

theorem cbWard_block_probe [DecidableEq I] (hp : 1 < p) (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool) (C : CbWardProbe (I × Fin p))
    (hc : cbWardAdmissible keep C) :
    cbWardProbeMean (cbWardSpectrum s T U hT hU hθ) C ≤ cbWardRayPrice s T U θ keep * cbWardSize C := by
  let B := checkerboardRootRayBlocks s T U T θ (1 - θ) 0
  let hB := checkerboardRootRayBlocks_posSemidef s T U T hT hU hT hθ.1
    (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
  let u := cbWardSpectrum s T U hT hU hθ
  let e := fun q : Fin 6 × (I × Fin p) ↦ u q.2
  obtain ⟨R, hR, he, heq⟩ := checkerboardRootRay_diagonalize (k := 6) B hB
  have hp := cbWard_block_subhalf hp s T U hT hU ht hu hθ
  have hb := (cbWard_probe_six u (fun i ↦ he (0, i))
    (cbWard_spectral_trace s T U hT hU ht hu hθ) (cbWard_spectral_purity s T U hT hU hθ)
    hp keep C hc).2
  have hY : cbWardRay s T U θ = checkerboardGaussianRayReadout e ∘ R := funext heq
  have hM : AEStronglyMeasurable (fun g ↦ (checkerboardGaussianRayReadout e g ^ 2)⁻¹)
      (Measure.map R (law (Fin p × (Fin 6 × I)))) := by
    rw [hR.map_eq]
    exact ((checkerboardGaussianRayReadout_measurable e).pow_const 2).inv.aestronglyMeasurable
  have h := integral_map hR.measurable.aemeasurable hM
  rw [hR.map_eq] at h
  refine hb.trans_eq ?_
  dsimp only [e] at h
  simp only [cbWardRayPrice, hY, Function.comp_apply, e]
  rw [h, mul_right_comm]

/-- A finite family of probes with a common energy budget. We only
use the expansion on normalized positive inputs. -/
def cbWardProbeExpansion [DecidableEq I] (s : Fin p) (T U : Matrix I I ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool) (budget value : ℝ) : Prop :=
  ∀ (hT : T.PosSemidef) (hU : U.PosSemidef), T.trace = 1 → U.trace = 1 →
    ∃ (n : ℕ) (C : Fin n → CbWardProbe (I × Fin p)), (∀ j, cbWardAdmissible keep (C j)) ∧
      (∑ j, cbWardSize (C j)) ≤ budget ∧
        value ≤ ∑ j, cbWardProbeMean (cbWardSpectrum s T U hT hU hθ) (C j)

theorem cbWard_probe_expansion_le [DecidableEq I] (hp : 1 < p) (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool) {budget value : ℝ}
    (h : cbWardProbeExpansion s T U hθ keep budget value) :
    value ≤ cbWardRayPrice s T U θ keep * budget := by
  obtain ⟨n, C, hC, hb, hv⟩ := h hT hU ht hu
  refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb (cbWard_ray_price hp s T U hT hU ht hu hθ keep).1))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ cbWard_block_probe hp s T U hT hU ht hu hθ keep (C j) (hC j)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- What remains at fixed angle: express the charge after root averaging
and spectator comparison using probes of total squared size at most the
actual input score. Their number and coefficients may depend on the exterior. -/
def CheckerboardWardProbeReduction (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) (R : ℝ) (p : ℕ := 2) : Prop :=
  let μ := gaussianGraphLaw G 6 p
  ∀ θ, ∀ hθ : θ ∈ Set.Icc (0 : ℝ) 1, ∃ f : (H → Fin p) → gaussianGraphSamples G 6 p → ℝ,
    (∀ h, Integrable (f h) μ) ∧
    (∀ h, ∀ᵐ z ∂μ, cbWardProbeExpansion (h ⟨x, hm⟩) (cbWardActive c x hx H U h z)
      (cbWardFull c x hx U z) hθ keep (checkerboardInputScore c x hx H U B keep h z) (f h z)) ∧
    cbWardMass μ (cbWardMixedScore c x hx H U B keep θ) ≤ cbWardRow keep * (R * cbWardMass μ f)

theorem cbWard_ray_of_probes (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) {R : ℝ} (hR : 0 ≤ R)
    (h : CheckerboardWardProbeReduction c x hx H U B hm keep R p) :
    CheckerboardWardRayAngles c x hx H U B hm keep R p := by
  intro θ hθ
  obtain ⟨f, hi, he, hb⟩ := h θ hθ
  have hr : 0 ≤ cbWardRow keep := by cases keep <;> norm_num [cbWardRow]
  refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR) hr)
  refine Finset.sum_le_sum fun j _ ↦ integral_mono_ae (hi j)
    (cbWard_weighted_ray hp c x hx H U B hm keep hθ j).1 ?_
  filter_upwards [he j, cbWard_inputs_ae_rows hp c x hx H U j] with z hz hd
  exact cbWard_probe_expansion_le hp (j ⟨x, hm⟩) _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 hθ keep hz

end PEPSProofs.ReadoutBorn

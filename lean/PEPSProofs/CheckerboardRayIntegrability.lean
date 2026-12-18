import PEPSProofs.CheckerboardLaplaceConditional

/-! Four positive coefficients of the joint quadratic readout give an
integrable Gaussian determinant tail on a checkerboard Laplace ray. At a
selected endpoint with bond dimension six, the retained row block repeats
a positive eigenvalue on at least six rows. -/

open MeasureTheory Set
open QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I]

private theorem checkerboardGaussianRayNormalizer_bounds (spectrum : I → ℝ)
    (hSpectrum : ∀ i, 0 ≤ spectrum i) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ checkerboardGaussianRayNormalizer spectrum t ∧
      checkerboardGaussianRayNormalizer spectrum t ≤ 1 := by
  unfold checkerboardGaussianRayNormalizer
  have hf (i : I) : 0 ≤ (1 + t * spectrum i)⁻¹ :=
    inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (hSpectrum i)))
  refine ⟨Finset.prod_nonneg fun i _ ↦ hf i, ?_⟩
  calc
    _ ≤ ∏ _i : I, (1 : ℝ) := Finset.prod_le_prod₀ (fun i _ ↦ hf i) fun i _ ↦
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (hSpectrum i)))
    _ = 1 := by simp

/-- A determinant normalizer is bounded by the contribution of any
four eigenvalues with a common strictly positive lower bound. -/
theorem checkerboardGaussianRayNormalizer_le_four (spectrum : I → ℝ)
    (hSpectrum : ∀ i, 0 ≤ spectrum i) (J : Finset I) (hCard : 4 ≤ J.card)
    {δ : ℝ} (hδ : 0 < δ) (hDominated : ∀ i ∈ J, δ ≤ spectrum i)
    {t : ℝ} (ht : 0 ≤ t) :
    checkerboardGaussianRayNormalizer spectrum t ≤ ((1 + t * δ) ^ 4)⁻¹ := by
  classical
  obtain ⟨K, hK, hCardK⟩ := Finset.exists_subset_card_eq hCard
  have hDen (i : I) : 0 < 1 + t * spectrum i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hSpectrum i))
  have hDenδ : 0 < 1 + t * δ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hδ.le)
  calc
    checkerboardGaussianRayNormalizer spectrum t ≤ ∏ i ∈ K, (1 + t * spectrum i)⁻¹ :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ K)
        (fun i _ ↦ (inv_pos.mpr (hDen i)).le) (fun i _ _ ↦
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (hSpectrum i))))
    _ ≤ ∏ _i ∈ K, (1 + t * δ)⁻¹ :=
      Finset.prod_le_prod₀ (fun i _ ↦ (inv_pos.mpr (hDen i)).le) (fun i hi ↦
        (inv_le_inv₀ (hDen i) hDenδ).mpr
          (add_le_add_right (mul_le_mul_of_nonneg_left (hDominated i (hK hi)) ht) 1))
    _ = _ := by rw [Finset.prod_const, hCardK, inv_pow]

/-- The original product-law ray weight is integrable when at least
four Gaussian eigenvalues have a uniform positive lower bound. The
marginal ray density is bounded near zero and by a constant times
`t⁻²` for large `t`. -/
theorem checkerboardGaussianRayWeight_integrable_of_four (spectrum : I → ℝ)
    (hSpectrum : ∀ i, 0 ≤ spectrum i) (J : Finset I) (hCard : 4 ≤ J.card)
    {δ : ℝ} (hδ : 0 < δ) (hDominated : ∀ i ∈ J, δ ≤ spectrum i)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) (hbB : ∀ t ∈ Ioi 0, b t ≤ B) :
    Integrable (checkerboardRayWeight b (checkerboardGaussianRayReadout spectrum))
      (checkerboardRayBase (law I)) := by
  let Y := checkerboardGaussianRayReadout spectrum
  let Z := checkerboardGaussianRayNormalizer spectrum
  let W := checkerboardRayWeight b Y
  let F (t : ℝ) := t ^ 2 * b t * Z t
  have hY : Measurable Y := by
    change Measurable (fun g : Sample I ↦ ∑ i, spectrum i * ‖coordinate i g‖ ^ 2)
    simp only [coordinate_apply]
    fun_prop
  have hY₀ (g : Sample I) : 0 ≤ Y g :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hSpectrum i) (sq_nonneg _)
  have hW : Measurable W := by
    change Measurable (fun z : ℝ × Sample I ↦ z.1 ^ 2 * b z.1 * Real.exp (-(z.1 * Y z.2)))
    fun_prop
  have hF : Measurable F := by
    dsimp only [F, Z, checkerboardGaussianRayNormalizer]
    fun_prop
  have hOne : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have hB : 0 ≤ B := (hb₀ 1 hOne).trans (hbB 1 hOne)
  have hF₀ (t : ℝ) (ht : 0 < t) : 0 ≤ F t :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hb₀ t ht))
      (checkerboardGaussianRayNormalizer_bounds spectrum hSpectrum t ht.le).1
  have hFInt : IntegrableOn F (Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    apply IntegrableOn.union
    · have hDom : IntegrableOn (fun _ : ℝ ↦ B) (Ioc 0 1) :=
        integrableOn_const (μ := volume) (by simp [Real.volume_Ioc])
      refine hDom.mono' hF.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      have hZ := checkerboardGaussianRayNormalizer_bounds spectrum hSpectrum t ht.1.le
      rw [Real.norm_of_nonneg (hF₀ t ht.1)]
      calc
        F t ≤ t ^ 2 * b t :=
          mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hb₀ t ht.1)) hZ.2
        _ ≤ (1 : ℝ) ^ 2 * B :=
          mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 2) (hbB t ht.1) (hb₀ t ht.1) (by norm_num)
        _ = B := by norm_num
    · have hPow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine (hPow.const_mul (B * (δ ^ 4)⁻¹)).mono' hF.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht₀ : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
      have hNorm : Z t ≤ (t * δ)⁻¹ ^ 4 := by
        refine (checkerboardGaussianRayNormalizer_le_four spectrum hSpectrum J hCard hδ
          hDominated ht₀.le).trans ?_
        rw [inv_pow]
        exact (inv_le_inv₀ (pow_pos (by positivity) _) (pow_pos (mul_pos ht₀ hδ) _)).mpr
          (pow_le_pow_left₀ (mul_nonneg ht₀.le hδ.le)
            (le_add_of_nonneg_left zero_le_one) 4)
      have hZ₀ := (checkerboardGaussianRayNormalizer_bounds spectrum hSpectrum t ht₀.le).1
      rw [Real.norm_of_nonneg (hF₀ t ht₀)]
      calc
        F t ≤ t ^ 2 * B * Z t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbB t ht₀) (sq_nonneg _)) hZ₀
        _ ≤ t ^ 2 * B * ((t * δ)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left hNorm (mul_nonneg (sq_nonneg _) hB)
        _ = (B * (δ ^ 4)⁻¹) * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht₀.le, Real.rpow_two]
          field_simp [ht₀.ne', hδ.ne']
  have hW₀ (t : ℝ) (ht : 0 < t) (g : Sample I) : 0 ≤ W (t, g) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hb₀ t ht)) (Real.exp_nonneg _)
  change Integrable W ((volume.restrict (Ioi (0 : ℝ))).prod (law I))
  refine (integrable_prod_iff hW.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hE : Integrable (fun g ↦ Real.exp (-(t * Y g))) (law I) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp ht).le (hY₀ g))
    exact hE.const_mul (t ^ 2 * b t)
  · apply hFInt.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    symm
    calc
      (∫ g, ‖W (t, g)‖ ∂law I) = ∫ g, W (t, g) ∂law I :=
        integral_congr_ae (ae_of_all _ fun g ↦ Real.norm_of_nonneg (hW₀ t ht g))
      _ = t ^ 2 * b t * checkerboardRayMass (law I) Y t := by
        dsimp only [W, checkerboardRayWeight, checkerboardRayMass]
        rw [integral_const_mul]
      _ = F t := by
        rw [checkerboardGaussianRayMass_eq hSpectrum (mem_Ioi.mp ht).le]

/-- An eigenvalue repeated on the retained row block gives the required
tail bound before adding the contributions of the unused rows. -/
theorem checkerboardGaussianRayWeight_integrable_of_repeated_eigenvalue
    {R : Type*} [Fintype R] (spectrum : I → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i)
    (rows : R ↪ I) (hRows : 4 ≤ Fintype.card R)
    {δ : ℝ} (hδ : 0 < δ) (hRepeated : ∀ r, δ ≤ spectrum (rows r))
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) (hbB : ∀ t ∈ Ioi 0, b t ≤ B) :
    Integrable (checkerboardRayWeight b (checkerboardGaussianRayReadout spectrum))
      (checkerboardRayBase (law I)) := by
  let J := (Finset.univ : Finset R).map rows
  have hCard : 4 ≤ J.card := by simpa [J] using hRows
  refine checkerboardGaussianRayWeight_integrable_of_four spectrum hSpectrum J hCard hδ ?_ hb hb₀ hbB
  intro i hi
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
  exact hRepeated r

/-- Positivity of a single retained block eigenvalue follows from
positive trace of the common mixed covariance coefficient. -/
theorem checkerboard_positiveEigenvalue_of_pos_trace [DecidableEq I] {M : Matrix I I ℂ}
    (hM : M.PosSemidef) (hTrace : 0 < M.trace.re) :
    ∃ i, 0 < hM.isHermitian.eigenvalues i := by
  have hSum : (∑ i, hM.isHermitian.eigenvalues i) = M.trace.re := by
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using
      (congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues).symm
  by_contra! h
  have hNonpos : (∑ i, hM.isHermitian.eigenvalues i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ h i
  rw [hSum] at hNonpos
  exact hTrace.not_ge hNonpos

/-- For a retained block repeated in the actual joint Gaussian spectrum,
positive trace and four retained rows give positivity of the quadratic
readout and integrability of its ray weight. The other eigenvalues may
belong to any nonnegative unused block. -/
theorem checkerboardGaussianRayWeight_integrable_of_retained_block
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) (hTrace : 0 < M.trace.re)
    (spectrum : J → ℝ) (hSpectrum : ∀ j, 0 ≤ spectrum j)
    (rows : R × I ↪ J) (hRows : 4 ≤ Fintype.card R)
    (hBlock : ∀ q, spectrum (rows q) = hM.isHermitian.eigenvalues q.2)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) (hbB : ∀ t ∈ Ioi 0, b t ≤ B) :
    (∃ j, 0 < spectrum j) ∧
      Integrable (checkerboardRayWeight b (checkerboardGaussianRayReadout spectrum))
        (checkerboardRayBase (law J)) := by
  obtain ⟨i, hi⟩ := checkerboard_positiveEigenvalue_of_pos_trace hM hTrace
  let κ : R ↪ J :=
    ⟨fun r ↦ rows (r, i), fun _ _ h ↦ congrArg Prod.fst (rows.injective h)⟩
  have hκ (r : R) : spectrum (κ r) = hM.isHermitian.eigenvalues i := hBlock (r, i)
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  refine ⟨hR.elim fun r ↦ ⟨κ r, (hκ r).symm ▸ hi⟩, ?_⟩
  exact checkerboardGaussianRayWeight_integrable_of_repeated_eigenvalue spectrum hSpectrum
    κ hRows hi (fun r ↦ by rw [hκ r]) hb hb₀ hbB

/-- A selected checkerboard endpoint has at least four retained rows
when the bond dimension is six. The same counting argument works for
any bond dimension at least four. -/
theorem checkerboard_four_le_retained_rows {D c o pₜ : ℕ} (hD : 4 ≤ D)
    (ho : 0 < o) (hpₜ : 0 < pₜ) : 4 ≤ (pₜ * D ^ c) * D ^ o := by
  have hD₀ : 0 < D := by omega
  have hPow : D ≤ D ^ o := by
    simpa only [pow_one] using Nat.pow_le_pow_right hD₀ (show 1 ≤ o from ho)
  have hpₜ' : 0 < pₜ * D ^ c := Nat.mul_pos hpₜ (Nat.pow_pos hD₀)
  calc
    4 ≤ D := hD
    _ ≤ D ^ o := hPow
    _ = 1 * D ^ o := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right (D ^ o) hpₜ'

/-- The covariance coefficient on each retained row has positive trace
for every nonzero nonnegative ray through the three normalized inputs.
The first two inputs have retained row normalization `k` and the third
has full row normalization `k₀`. -/
theorem checkerboard_mixedRay_retainedBlock_posSemidef_trace_pos [DecidableEq I]
    (T T' U : Matrix I I ℂ) (hT : T.PosSemidef) (hT' : T'.PosSemidef) (hU : U.PosSemidef)
    (hTrT : T.trace.re = 1) (hTrT' : T'.trace.re = 1) (hTrU : U.trace.re = 1)
    {k k₀ : ℕ} (hk : 0 < k) (hk₀ : 0 < k₀)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hSum : 0 < a + b + c) :
    let M := (a / k : ℝ) • T + (b / k : ℝ) • T' + (c / k₀ : ℝ) • U
    M.PosSemidef ∧ 0 < M.trace.re := by
  intro M
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk₀' : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have ha' : 0 ≤ a / (k : ℝ) := div_nonneg ha hk'.le
  have hb' : 0 ≤ b / (k : ℝ) := div_nonneg hb hk'.le
  have hc' : 0 ≤ c / (k₀ : ℝ) := div_nonneg hc hk₀'.le
  refine ⟨((hT.smul ha').add (hT'.smul hb')).add (hU.smul hc'), ?_⟩
  have hTr : M.trace.re = a / k + b / k + c / k₀ := by
    simp only [M, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
      Complex.real_smul, Complex.re_ofReal_mul, hTrT, hTrT', hTrU, mul_one]
  rw [hTr]
  have hPositive : 0 < a ∨ 0 < b ∨ 0 < c := by
    by_contra! h
    linarith [h.1, h.2.1, h.2.2]
  rcases hPositive with h | h | h
  · linarith [div_pos h hk']
  · linarith [div_pos h hk']
  · linarith [div_pos h hk₀']

end PEPSProofs.ReadoutBorn

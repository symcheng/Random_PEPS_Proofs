import PEPSProofs.ProjectedFillLaw
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact inverse Gram moments at physical dimension two. -/

namespace PEPSProofs

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian Filter Set
open scoped BigOperators ComplexConjugate Topology

noncomputable section

private theorem phaseColumnEnergy_measurable (p : ℕ) :
    Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  unfold gaussianColumnEnergy
  simp_rw [norm_coordinate_sq]
  fun_prop

private theorem phaseColumnEnergy_nonneg {p : ℕ} (x : Sample (Fin p)) :
    0 ≤ gaussianColumnEnergy x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem phaseColumnInvSqrt_integrable {p : ℕ} (hp : 0 < p) :
    Integrable (fun x : Sample (Fin p) ↦ (Real.sqrt (gaussianColumnEnergy x))⁻¹)
      (law (Fin p)) := by
  have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hfun (x : Sample (Fin p)) :
      (Real.sqrt (gaussianColumnEnergy x))⁻¹ =
        (Real.sqrt (p : ℝ))⁻¹ * gaussianColumnMean x ^ (-(1 / 2) : ℝ) := by
    rw [gaussianColumnMean, Real.rpow_neg (div_nonneg (phaseColumnEnergy_nonneg x) hpR),
      Real.rpow_div_two_eq_sqrt 1 (div_nonneg (phaseColumnEnergy_nonneg x) hpR), Real.rpow_one, Real.sqrt_div' _ hpR, inv_div, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hp)), one_mul]
  simp_rw [hfun]
  exact (gaussianColumn_inverse_half_integrable hp).const_mul _

private theorem phaseColumn_exp_moment (p : ℕ) (u : ℝ) :
    (∫ x : Sample (Fin p), Real.exp (-gaussianColumnEnergy x * u ^ 2) ∂law (Fin p)) =
      ((1 + u ^ 2) ^ p)⁻¹ := by
  have hsum (x : Sample (Fin p)) :
      -gaussianColumnEnergy x * u ^ 2 = ∑ i, -(u ^ 2) * ‖coordinate i x‖ ^ 2 := by
    rw [gaussianColumnEnergy, ← Finset.mul_sum]
    ring
  simp_rw [hsum]
  rw [integral_exp_sum_mul_norm_coordinate_sq _ (fun _ ↦ by nlinarith [sq_nonneg u])]
  simp

private theorem phaseColumn_halfLaplace {p : ℕ} (hp : 0 < p) :
    (Real.sqrt Real.pi / 2) *
      (∫ x : Sample (Fin p), (Real.sqrt (gaussianColumnEnergy x))⁻¹ ∂law (Fin p)) =
        ∫ u : ℝ in Ioi 0, ((1 + u ^ 2) ^ p)⁻¹ := by
  let μ := law (Fin p)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let f : Sample (Fin p) × ℝ → ℝ := fun q ↦
    Real.exp (-gaussianColumnEnergy q.1 * q.2 ^ 2)
  let c := Real.sqrt Real.pi / 2
  have hm : Measurable f :=
    ((phaseColumnEnergy_measurable p).comp measurable_fst).neg.mul
      (measurable_snd.pow_const 2) |>.exp
  have hc (x : Sample (Fin p)) :
      (∫ u, f (x,u) ∂ν) = c * (Real.sqrt (gaussianColumnEnergy x))⁻¹ := by
    change (∫ u : ℝ in Ioi 0, Real.exp (-gaussianColumnEnergy x * u ^ 2)) = _
    rw [integral_gaussian_Ioi, Real.sqrt_div' _ (phaseColumnEnergy_nonneg x)]
    unfold c
    ring
  have hs : ∀ᵐ x ∂μ, Integrable (fun u ↦ f (x,u)) ν := by
    filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
    exact (integrable_exp_neg_mul_sq hx).integrableOn
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hs, ?_⟩
    have hnorm (x : Sample (Fin p)) (u : ℝ) : ‖f (x,u)‖ = f (x,u) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [hnorm, hc]
    exact (phaseColumnInvSqrt_integrable hp).const_mul c
  calc
    _ = ∫ x, ∫ u, f (x,u) ∂ν ∂μ := by simp_rw [hc, integral_const_mul]; rfl
    _ = ∫ u, ∫ x, f (x,u) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by simp_rw [f, μ, phaseColumn_exp_moment]; rfl


private theorem phaseIntegralCauchySquare :
    (∫ u : ℝ in Ioi 0, ((1 + u ^ 2) ^ 2)⁻¹) = Real.pi / 4 := by
  let F (u : ℝ) := (Real.arctan u + u / (1 + u ^ 2)) / 2
  have hderiv (u : ℝ) (_ : u ∈ Ici 0) :
      HasDerivAt F (((1 + u ^ 2) ^ 2)⁻¹) u := by
    have hd := (hasDerivAt_id u).div (((hasDerivAt_id u).pow 2).const_add 1)
      (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
    convert ((Real.hasDerivAt_arctan' u).add hd).div_const 2 using 1
    · funext x
      simp [F, div_eq_mul_inv]
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, one_mul]
      field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]
      ring
  have hi : IntegrableOn (fun u : ℝ ↦ ((1 + u ^ 2) ^ 2)⁻¹) (Ioi 0) := by
    refine integrable_inv_one_add_sq.integrableOn.mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (u ^ 2)])
  have hzero : Tendsto (fun u : ℝ ↦ u / (1 + u ^ 2)) atTop (𝓝 0) := by
    have hnonneg : ∀ᶠ u : ℝ in atTop, 0 ≤ u / (1 + u ^ 2) :=
      (eventually_ge_atTop 0).mono fun u hu ↦ by positivity
    have hle : ∀ᶠ u : ℝ in atTop, u / (1 + u ^ 2) ≤ u⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [← one_div]
      exact (div_le_div_iff₀ (by positivity) hu).2 (by ring_nf; linarith)
    exact squeeze_zero' hnonneg hle tendsto_inv_atTop_zero
  have hlimit : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have harctan := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have h := (harctan.add hzero).div_const 2
    convert h using 2
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi hlimit]
  simp [F]

/-- The inverse norm has mean √π for one physical coordinate and √π/2 for two. -/
theorem phaseColumnInvSqrt_moments :
    ((∫ x : Sample (Fin 1), (Real.sqrt (gaussianColumnEnergy x))⁻¹ ∂law (Fin 1)) =
      Real.sqrt Real.pi) ∧
    ((∫ x : Sample (Fin 2), (Real.sqrt (gaussianColumnEnergy x))⁻¹ ∂law (Fin 2)) =
      Real.sqrt Real.pi / 2) := by
  have hc : (0 : ℝ) < Real.sqrt Real.pi / 2 := by positivity
  have hsq := Real.sq_sqrt Real.pi_pos.le
  constructor
  · apply mul_left_cancel₀ hc.ne'
    simpa [Real.arctan_zero, show Real.sqrt Real.pi / 2 * Real.sqrt Real.pi = Real.pi / 2 by
      nlinarith] using phaseColumn_halfLaplace (p := 1) (by decide)
  · apply mul_left_cancel₀ hc.ne'
    simpa [show Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) = Real.pi / 4 by
      nlinarith, phaseIntegralCauchySquare] using phaseColumn_halfLaplace (p := 2) (by decide)


/-- Project a physical column onto a complex unit vector using the existing
Gaussian projection law. The sole output row is standard circular Gaussian. -/
private def phaseSingletonCollapse (φ : Fin 2 → ℂ) (x : Sample (Fin 2)) : Sample (Fin 1) :=
  gaussianArrayColumns (gaussianCollapsePhysical φ
    (gaussianArrayOfColumns (fun _ : Unit ↦ x))) ()

private theorem phaseSingletonCollapse_measurePreserving (φ : Fin 2 → ℂ)
    (hφ : ∑ r, Complex.normSq (φ r) = 1) :
    MeasurePreserving (phaseSingletonCollapse φ) (law (Fin 2)) (law (Fin 1)) := by
  have ha : MeasurePreserving (fun x : Sample (Fin 2) ↦ (fun _ : Unit ↦ x))
      (law (Fin 2)) (gaussianColumnsLaw Unit 2) :=
    (measurePreserving_funUnique (law (Fin 2)) Unit).symm _
  have hb := gaussianArrayOfColumns_measurePreserving (ι := Unit) 2
  have hc := gaussianCollapsePhysical_measurePreserving (ι := Unit) φ hφ
  have hd := gaussianArrayColumns_measurePreserving (ι := Unit) 1
  have he : MeasurePreserving (fun x : Unit → Sample (Fin 1) ↦ x ())
      (gaussianColumnsLaw Unit 1) (law (Fin 1)) := measurePreserving_eval _ ()
  exact he.comp (hd.comp (hc.comp (hb.comp ha)))

private theorem phaseSingletonCollapse_coordinate (φ : Fin 2 → ℂ) (x : Sample (Fin 2)) :
    coordinate 0 (phaseSingletonCollapse φ x) = ∑ r, conj (φ r) * coordinate r x := by
  have h : coordinate 0 (phaseSingletonCollapse φ x) =
      coordinate (0, ()) (gaussianCollapsePhysical φ
        (gaussianArrayOfColumns (fun _ : Unit ↦ x))) := by
    simp only [coordinate_apply, phaseSingletonCollapse, gaussianArrayColumns]
  rw [h, coordinate_gaussianCollapsePhysical]
  simp only [coordinate_apply, gaussianArrayOfColumns, Complex.star_def]

private def phaseColumnDot (a b : Sample (Fin 2)) : ℂ :=
  ∑ r : Fin 2, coordinate r a * conj (coordinate r b)

private theorem phaseColumnDot_measurable :
    Measurable (fun q : Sample (Fin 2) × Sample (Fin 2) ↦ phaseColumnDot q.1 q.2) := by
  unfold phaseColumnDot
  simp_rw [coordinate_apply]
  fun_prop

private def phaseUnitColumn (a : Sample (Fin 2)) (r : Fin 2) : ℂ :=
  coordinate r a / (Real.sqrt (gaussianColumnEnergy a) : ℂ)

private theorem phaseUnitColumn_unit (a : Sample (Fin 2)) (ha : 0 < gaussianColumnEnergy a) :
    ∑ r, Complex.normSq (phaseUnitColumn a r) = 1 := by
  simp_rw [phaseUnitColumn, Complex.normSq_div, Complex.normSq_eq_norm_sq,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha.le]
  rw [← Finset.sum_div]
  rw [← gaussianColumnEnergy]
  exact div_self ha.ne'

private theorem phaseColumnDot_eq_collapse (a b : Sample (Fin 2))
    (ha : 0 < gaussianColumnEnergy a) :
    phaseColumnDot a b = (Real.sqrt (gaussianColumnEnergy a) : ℂ) *
      conj (coordinate 0 (phaseSingletonCollapse (phaseUnitColumn a) b)) := by
  rw [phaseSingletonCollapse_coordinate, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, starRingEnd_self_apply]
  unfold phaseUnitColumn
  have h : (Real.sqrt (gaussianColumnEnergy a) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 ha).ne'
  field_simp

private theorem phaseOneCoord_norm (a : Sample (Fin 1)) :
    ‖coordinate 0 a‖ = Real.sqrt (gaussianColumnEnergy a) := by
  rw [gaussianColumnEnergy, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private theorem phase_integral_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g μ ν)
    {f : Ω' → ℝ} (hf : Integrable f ν) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hg.map_eq] at hf ⊢
  exact (integral_map hg.aemeasurable hf.aestronglyMeasurable).symm

private theorem phaseColumnDot_slice (a : Sample (Fin 2)) (ha : 0 < gaussianColumnEnergy a) :
    (∀ᵐ b ∂law (Fin 2), phaseColumnDot a b ≠ 0) ∧
    Integrable (fun b ↦ ‖phaseColumnDot a b‖⁻¹) (law (Fin 2)) ∧
    (∫ b, ‖phaseColumnDot a b‖⁻¹ ∂law (Fin 2)) =
      Real.sqrt Real.pi * (Real.sqrt (gaussianColumnEnergy a))⁻¹ := by
  let g := phaseSingletonCollapse (phaseUnitColumn a)
  let c := (Real.sqrt (gaussianColumnEnergy a))⁻¹
  have hg := phaseSingletonCollapse_measurePreserving _ (phaseUnitColumn_unit a ha)
  have hNorm (b : Sample (Fin 2)) :
      ‖phaseColumnDot a b‖ = Real.sqrt (gaussianColumnEnergy a) *
        Real.sqrt (gaussianColumnEnergy (g b)) := by
    rw [phaseColumnDot_eq_collapse a b ha, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj, phaseOneCoord_norm]
  have hInv (b : Sample (Fin 2)) : ‖phaseColumnDot a b‖⁻¹ =
      c * (Real.sqrt (gaussianColumnEnergy (g b)))⁻¹ := by
    simp [hNorm b, c, mul_comm]
  have hi := phaseColumnInvSqrt_integrable (p := 1) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have hpos := hg.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos (p := 1) (by decide))
    filter_upwards [hpos] with b hb
    apply norm_pos_iff.mp
    rw [hNorm]
    exact mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  · simp_rw [hInv]
    exact (hg.integrable_comp_of_integrable hi).const_mul c
  · simp_rw [hInv]
    rw [integral_const_mul]
    change c * (∫ b, (Real.sqrt (gaussianColumnEnergy
      (phaseSingletonCollapse (phaseUnitColumn a) b)))⁻¹ ∂law (Fin 2)) = _
    rw [phase_integral_comp hg hi, phaseColumnInvSqrt_moments.1]
    exact mul_comm _ _

private theorem phaseColumnDot_product :
    let μ := law (Fin 2)
    (∀ᵐ q ∂μ.prod μ, phaseColumnDot q.1 q.2 ≠ 0) ∧
    Integrable (fun q ↦ ‖phaseColumnDot q.1 q.2‖⁻¹) (μ.prod μ) ∧
    (∫ q, ‖phaseColumnDot q.1 q.2‖⁻¹ ∂μ.prod μ) = Real.pi / 2 := by
  intro μ
  let f : Sample (Fin 2) × Sample (Fin 2) → ℝ := fun q ↦ ‖phaseColumnDot q.1 q.2‖⁻¹
  have hf : Measurable f := phaseColumnDot_measurable.norm.inv
  have hb : ∀ᵐ a ∂μ, (∀ᵐ b ∂μ, phaseColumnDot a b ≠ 0) ∧
      Integrable (fun b ↦ f (a,b)) μ ∧
      (∫ b, f (a,b) ∂μ) = Real.sqrt Real.pi * (Real.sqrt (gaussianColumnEnergy a))⁻¹ := by
    filter_upwards [gaussianColumnEnergy_ae_pos (p := 2) (by decide)] with a ha
    exact phaseColumnDot_slice a ha
  have hpos : ∀ᵐ q ∂μ.prod μ, phaseColumnDot q.1 q.2 ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun phaseColumnDot_measurable measurable_const).compl)).2
      (hb.mono fun _ h ↦ h.1)
  have hInner :
      (fun a ↦ ∫ b, f (a,b) ∂μ) =ᵐ[μ]
        fun a ↦ Real.sqrt Real.pi * (Real.sqrt (gaussianColumnEnergy a))⁻¹ :=
    hb.mono fun _ h ↦ h.2.2
  have hi : Integrable f (μ.prod μ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨hb.mono (fun _ h ↦ h.2.1), ?_⟩
    have hnorm (a b : Sample (Fin 2)) : ‖f (a,b)‖ = f (a,b) :=
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))
    simp_rw [hnorm]
    exact ((phaseColumnInvSqrt_integrable (p := 2) (by decide)).const_mul _).congr hInner.symm
  refine ⟨hpos, hi, ?_⟩
  change (∫ q, f q ∂μ.prod μ) = _
  rw [integral_prod f hi, integral_congr_ae hInner, integral_const_mul, phaseColumnInvSqrt_moments.2]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Unnormalized physical trace of one site's double tensor. -/
def phaseGram {ι : Type*} [Fintype ι] (i j : ι) (x : Sample (Fin 2 × ι)) : ℂ :=
  ∑ s, coordinate (s, i) x * conj (coordinate (s, j) x)

@[fun_prop] theorem phaseGram_measurable {ι : Type*} [Fintype ι] (i j : ι) :
    Measurable (phaseGram i j) := by
  unfold phaseGram
  simp only [coordinate_apply]
  fun_prop

/-- First moment of the unnormalized Gram entry. -/
theorem phaseGram_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Integrable (phaseGram i j) (law (Fin 2 × ι)) ∧
      (∫ x, phaseGram i j x ∂law (Fin 2 × ι)) = if i = j then 2 else 0 := by
  have hi (s : Fin 2) : Integrable
      (fun x ↦ coordinate (s, i) x * conj (coordinate (s, j) x)) (law (Fin 2 × ι)) :=
    (memLp_coordinate_mul_conj (s, i) (s, j)).integrable one_le_two
  unfold phaseGram
  refine ⟨integrable_finsetSum _ fun s _ ↦ hi s, ?_⟩
  rw [integral_finsetSum _ (fun s _ ↦ hi s)]
  simp only [integral_coordinate_mul_conj, delta, Prod.mk.injEq, true_and, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  split <;> norm_num

private theorem phaseGram_diagonal {ι : Type*} [Fintype ι] (i : ι)
    (x : Sample (Fin 2 × ι)) :
    phaseGram i i x = (gaussianColumnEnergy (gaussianArrayColumns x i) : ℂ) := by
  simp only [phaseGram, gaussianColumnEnergy, Complex.ofReal_sum, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, coordinate_apply, gaussianArrayColumns]

private theorem phaseColumn_inv_moment :
    Integrable (fun x : Sample (Fin 2) ↦ (gaussianColumnEnergy x)⁻¹) (law (Fin 2)) ∧
      (∫ x : Sample (Fin 2), (gaussianColumnEnergy x)⁻¹ ∂law (Fin 2)) = 1 := by
  have h := gaussianColumn_inverse_mean (p := 2) (by decide)
  norm_num [inv_div, div_eq_mul_inv, integral_const_mul] at h
  constructor
  · convert h.1.const_mul (1 / 2 : ℝ) using 1
    ext x
    ring
  · linarith [h.2]

private theorem phasePairColumns_measurePreserving {ι : Type*} [Fintype ι]
    (i j : ι) (hij : i ≠ j) :
    MeasurePreserving (fun x : Sample (Fin 2 × ι) ↦
      (gaussianArrayColumns x i, gaussianArrayColumns x j))
      (law (Fin 2 × ι)) ((law (Fin 2)).prod (law (Fin 2))) := by
  let μ : ι → Measure (Sample (Fin 2)) := fun _ ↦ law (Fin 2)
  have hInd : iIndepFun (fun i (x : ι → Sample (Fin 2)) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hp : MeasurePreserving (fun x : ι → Sample (Fin 2) ↦ (x i, x j))
      (Measure.pi μ) ((law (Fin 2)).prod (law (Fin 2))) :=
    ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by
      rw [(hInd.indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq]⟩
  exact hp.comp (gaussianArrayColumns_measurePreserving 2)

/-- The reciprocal entry mean is exactly 1 on the diagonal and π/2 off the diagonal. -/
theorem phaseGram_reciprocal_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∀ᵐ x ∂law (Fin 2 × ι), phaseGram i j x ≠ 0) ∧
    Integrable (fun x ↦ ‖phaseGram i j x‖⁻¹) (law (Fin 2 × ι)) ∧
    (∫ x, ‖phaseGram i j x‖⁻¹ ∂law (Fin 2 × ι)) =
      if i = j then 1 else Real.pi / 2 := by
  by_cases hij : i = j
  · subst j
    simp only [phaseGram_diagonal, Complex.norm_real,
      Real.norm_of_nonneg (phaseColumnEnergy_nonneg _)]
    have h := (measurePreserving_eval (fun _ : ι ↦ law (Fin 2)) i).comp
      (gaussianArrayColumns_measurePreserving 2)
    refine ⟨?_, h.integrable_comp_of_integrable phaseColumn_inv_moment.1,
      (phase_integral_comp h phaseColumn_inv_moment.1).trans phaseColumn_inv_moment.2⟩
    filter_upwards [h.quasiMeasurePreserving.ae
      (gaussianColumnEnergy_ae_pos (p := 2) (by decide))] with x hx
    exact Complex.ofReal_ne_zero.mpr hx.ne'
  · have h := phasePairColumns_measurePreserving i j hij
    have heq (x : Sample (Fin 2 × ι)) : phaseGram i j x =
        phaseColumnDot (gaussianArrayColumns x i) (gaussianArrayColumns x j) := by
      simp only [phaseGram, phaseColumnDot, coordinate_apply, gaussianArrayColumns]
    simp_rw [heq, ite_eq_right hij]
    exact ⟨h.quasiMeasurePreserving.ae phaseColumnDot_product.1,
      h.integrable_comp_of_integrable phaseColumnDot_product.2.1,
      (phase_integral_comp h phaseColumnDot_product.2.1).trans phaseColumnDot_product.2.2⟩

end

end PEPSProofs

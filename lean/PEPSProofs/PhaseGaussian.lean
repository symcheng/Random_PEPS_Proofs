import PEPSProofs.PhaseReciprocalMoments
import PEPSProofs.Sign
import PEPSProofs.TorusSmall

/-! End-to-end phase cancellation for the original independent Gaussian PEPS. -/

namespace PEPSProofs

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian Filter Set
open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusBondNetwork_one)
open scoped BigOperators ComplexConjugate Topology

noncomputable section

section ProductLaw

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {J : V → Type*} [∀ v, Fintype (J v)] {D : ℕ}

/-- The original Gaussian law as a product over sites, with arbitrary virtual leg indices. -/
abbrev phaseGaussianLaw (J : V → Type*) [∀ v, Fintype (J v)] :
    Measure ((v : V) → Sample (Fin 2 × J v)) :=
  Measure.pi fun v ↦ law (Fin 2 × J v)

/-- A ket-bra double-layer weight for one assignment of the paired bond indices. -/
def phaseGaussianWeight (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) (η : (E → Fin D) × (E → Fin D)) : ℂ :=
  ∏ v, phaseGram (restrict v η.1) (restrict v η.2) (A v)

/-- The sum of the moduli of all double-layer weights, (Z_{\mathrm{abs}}). -/
def phaseGaussianAbsolute (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) : ℝ :=
  absoluteSum (phaseGaussianWeight restrict A)

/-- The positive partition function is the squared norm of the Gaussian PEPS. -/
def phaseGaussianSquaredNorm (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) : ℝ :=
  ∑ σ : V → Fin 2, Complex.normSq
    (∑ η : E → Fin D, ∏ v, coordinate (σ v, restrict v η) (A v))

theorem phaseGaussianSquaredNorm_eq_doubleLayer (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) :
    (phaseGaussianSquaredNorm restrict A : ℂ) = ∑ η, phaseGaussianWeight restrict A η := by
  classical
  simpa only [phaseGaussianSquaredNorm, phaseGaussianWeight, phaseGram, Fintype.sum_prod_type,
    Fintype.piFinset_univ, Complex.star_def] using
    (finite_double_layer_summation (P := fun _ ↦ Fin 2) (fun _ ↦ Finset.univ)
      (fun v s η ↦ coordinate (s, restrict v η) (A v)))

private theorem phaseGaussianSquaredNorm_nonneg (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) : 0 ≤ phaseGaussianSquaredNorm restrict A :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private theorem phaseGaussianSquaredNorm_le_absolute (restrict : (v : V) → (E → Fin D) → J v)
    (A : (v : V) → Sample (Fin 2 × J v)) :
    phaseGaussianSquaredNorm restrict A ≤ phaseGaussianAbsolute restrict A := by
  have h := norm_sum_le (Finset.univ : Finset ((E → Fin D) × (E → Fin D)))
    (phaseGaussianWeight restrict A)
  rw [← phaseGaussianSquaredNorm_eq_doubleLayer, Complex.norm_real,
    Real.norm_of_nonneg (phaseGaussianSquaredNorm_nonneg restrict A)] at h
  exact h

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
@[fun_prop] private theorem phaseGaussianWeight_measurable
    (restrict : (v : V) → (E → Fin D) → J v) (η : (E → Fin D) × (E → Fin D)) :
    Measurable (fun A ↦ phaseGaussianWeight restrict A η) := by
  unfold phaseGaussianWeight
  exact Finset.measurable_fun_prod _ fun v _ ↦
    (phaseGram_measurable _ _).comp (measurable_pi_apply v)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem phaseGaussianWeight_moment (restrict : (v : V) → (E → Fin D) → J v)
    (hcover : ∀ x y, (∀ v, restrict v x = restrict v y) → x = y)
    (η : (E → Fin D) × (E → Fin D)) :
    Integrable (fun A ↦ phaseGaussianWeight restrict A η) (phaseGaussianLaw J) ∧
      (∫ A, phaseGaussianWeight restrict A η ∂phaseGaussianLaw J) =
        @ite ℂ (η.1 = η.2) (Classical.propDecidable _) (2 ^ Fintype.card V) 0 := by
  classical
  unfold phaseGaussianWeight
  refine ⟨Integrable.fintype_prod_dep fun v ↦ (phaseGram_moment _ _).1, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp_rw [(phaseGram_moment _ _).2]
  split_ifs with h
  · simp [h]
  · have hn : ∃ v, restrict v η.1 ≠ restrict v η.2 := by
      by_contra! hEq
      exact h (hcover _ _ hEq)
    obtain ⟨v, hv⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Expected norm contraction, computed by the surviving diagonal bond assignments. -/
theorem phaseGaussianSquaredNorm_moment (restrict : (v : V) → (E → Fin D) → J v)
    (hcover : ∀ x y, (∀ v, restrict v x = restrict v y) → x = y) :
    Integrable (phaseGaussianSquaredNorm restrict) (phaseGaussianLaw J) ∧
      (∫ A, phaseGaussianSquaredNorm restrict A ∂phaseGaussianLaw J) =
        (2 : ℝ) ^ Fintype.card V * (D : ℝ) ^ Fintype.card E := by
  classical
  have hi η := (phaseGaussianWeight_moment restrict hcover η).1
  have hSum := integrable_finsetSum Finset.univ fun η _ ↦ hi η
  have hRe (A : (v : V) → Sample (Fin 2 × J v)) :
      (∑ η, phaseGaussianWeight restrict A η).re = phaseGaussianSquaredNorm restrict A := by
    rw [← phaseGaussianSquaredNorm_eq_doubleLayer, Complex.ofReal_re]
  refine ⟨hSum.re.congr (ae_of_all _ hRe), ?_⟩
  simp_rw [← hRe]
  change (∫ A, RCLike.re (∑ η, phaseGaussianWeight restrict A η) ∂phaseGaussianLaw J) = _
  rw [integral_re hSum, integral_finsetSum _ fun η _ ↦ hi η]
  simp_rw [(phaseGaussianWeight_moment restrict hcover _).2]
  rw [Fintype.sum_prod_type]
  have hDiag (x : E → Fin D) :
      (∑ y : E → Fin D, @ite ℂ (x = y) (Classical.propDecidable _) (2 ^ Fintype.card V) 0)
        = 2 ^ Fintype.card V := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [hDiag]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  change ((D : ℂ) ^ Fintype.card E * (2 : ℂ) ^ Fintype.card V).re = _
  rw [h2, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem phaseGaussianWeight_reciprocal_moment
    (restrict : (v : V) → (E → Fin D) → J v) (η : (E → Fin D) × (E → Fin D)) :
    (∀ᵐ A ∂phaseGaussianLaw J, 0 < ‖phaseGaussianWeight restrict A η‖) ∧
    Integrable (fun A ↦ ‖phaseGaussianWeight restrict A η‖⁻¹) (phaseGaussianLaw J) ∧
    (∫ A, ‖phaseGaussianWeight restrict A η‖⁻¹ ∂phaseGaussianLaw J) ≤
      (Real.pi / 2) ^ Fintype.card V := by
  classical
  let μ : (v : V) → Measure (Sample (Fin 2 × J v)) := fun v ↦ law (Fin 2 × J v)
  let g (v : V) := phaseGram (restrict v η.1) (restrict v η.2)
  have hm (v : V) := phaseGram_reciprocal_moment (restrict v η.1) (restrict v η.2)
  have hn : ∀ᵐ A ∂Measure.pi μ, ∀ v, g v (A v) ≠ 0 :=
    ae_all_iff.2 fun v ↦ (measurePreserving_eval μ v).quasiMeasurePreserving.ae (hm v).1
  have hInv (A : (v : V) → Sample (Fin 2 × J v)) :
      ‖phaseGaussianWeight restrict A η‖⁻¹ = ∏ v, ‖g v (A v)‖⁻¹ := by
    rw [phaseGaussianWeight, norm_prod, Finset.prod_inv_distrib]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hn] with A hA
    rw [phaseGaussianWeight, norm_prod]
    exact Finset.prod_pos fun v _ ↦ norm_pos_iff.mpr (hA v)
  · simp only [hInv]
    exact Integrable.fintype_prod_dep fun v ↦ (hm v).2.1
  · simp only [hInv]
    change (∫ A, ∏ v, ‖g v (A v)‖⁻¹ ∂Measure.pi μ) ≤ _
    rw [integral_fintype_prod_eq_prod (μ := μ) (fun v a ↦ ‖g v a‖⁻¹)]
    calc
      _ ≤ ∏ _ : V, Real.pi / 2 := by
        apply Finset.prod_le_prod₀
        · exact fun v _ ↦ integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
        · intro v _
          change (∫ x, ‖phaseGram (restrict v η.1) (restrict v η.2) x‖⁻¹ ∂μ v) ≤ _
          rw [(hm v).2.2]
          split
          · linarith [Real.pi_gt_three]
          · rfl
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- The finite arithmetic–harmonic mean inequality in the reciprocal form needed here. -/
private theorem inverse_sum_le_average_inverse {K : Type*} [Fintype K] [Nonempty K]
    (w : K → ℝ) (hw : ∀ k, 0 < w k) :
    (∑ k, w k)⁻¹ ≤ (∑ k, (w k)⁻¹) / (Fintype.card K : ℝ) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ)
    (Finset.univ : Finset K) (r := fun _ ↦ 1) (f := w) (g := fun k ↦ (w k)⁻¹)
    (fun k _ ↦ (hw k).le) (fun k _ ↦ inv_nonneg.mpr (hw k).le)
    (fun k _ ↦ by rw [one_pow, mul_inv_cancel₀ (hw k).ne'])
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hp : 0 < (Fintype.card K : ℝ) ^ 2 := by positivity
  have hs : 0 < ∑ k, w k := Finset.sum_pos (fun k _ ↦ hw k) Finset.univ_nonempty
  rw [le_div_iff₀ hp, ← div_eq_inv_mul, div_le_iff₀ hs, mul_comm]
  exact h

omit [DecidableEq V] in
/-- The reciprocal absolute-partition moment from the finite arithmetic–harmonic mean. -/
theorem phaseGaussianAbsolute_reciprocal_moment
    (restrict : (v : V) → (E → Fin D) → J v) (hD : 0 < D) :
    (∀ᵐ A ∂phaseGaussianLaw J, 0 < phaseGaussianAbsolute restrict A) ∧
    Integrable (fun A ↦ (phaseGaussianAbsolute restrict A)⁻¹) (phaseGaussianLaw J) ∧
    (∫ A, (phaseGaussianAbsolute restrict A)⁻¹ ∂phaseGaussianLaw J) ≤
      (Real.pi / 2) ^ Fintype.card V / (D : ℝ) ^ (2 * Fintype.card E) := by
  classical
  let K := (E → Fin D) × (E → Fin D)
  let : NeZero D := ⟨hD.ne'⟩
  let M : ℝ := Fintype.card K
  let w A (η : K) := ‖phaseGaussianWeight restrict A η‖
  have hpos : ∀ᵐ A ∂phaseGaussianLaw J, ∀ η : K, 0 < w A η :=
    ae_all_iff.2 fun η ↦ (phaseGaussianWeight_reciprocal_moment restrict η).1
  have hAbsPos : ∀ᵐ A ∂phaseGaussianLaw J, 0 < phaseGaussianAbsolute restrict A := by
    filter_upwards [hpos] with A hA
    exact Finset.sum_pos (fun η _ ↦ hA η) Finset.univ_nonempty
  have hInt (η : K) := (phaseGaussianWeight_reciprocal_moment restrict η).2.1
  let majorant A := (∑ η : K, (w A η)⁻¹) / M ^ 2
  have hMajorInt : Integrable majorant (phaseGaussianLaw J) :=
    (integrable_finsetSum Finset.univ fun η _ ↦ hInt η).div_const _
  have hle : ∀ᵐ A ∂phaseGaussianLaw J, (phaseGaussianAbsolute restrict A)⁻¹ ≤ majorant A :=
    hpos.mono fun A hA ↦ inverse_sum_le_average_inverse (w A) hA
  have hmeas : Measurable (fun A ↦ (phaseGaussianAbsolute restrict A)⁻¹) :=
    (Finset.measurable_fun_sum _ fun η _ ↦ (phaseGaussianWeight_measurable restrict η).norm).inv
  have hIntAbs : Integrable (fun A ↦ (phaseGaussianAbsolute restrict A)⁻¹) (phaseGaussianLaw J) := by
    refine hMajorInt.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hAbsPos, hle] with A hA hA'
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
    exact hA'
  refine ⟨hAbsPos, hIntAbs, (integral_mono_ae hIntAbs hMajorInt hle).trans ?_⟩
  have hM : M = (D : ℝ) ^ (2 * Fintype.card E) := by
    simp [M, K, Fintype.card_prod, Fintype.card_fin,
      Nat.mul_comm 2, pow_mul, pow_two]
  have hMpos : 0 < M := by rw [hM]; positivity
  calc
    _ = (∑ η : K, ∫ A, (w A η)⁻¹ ∂phaseGaussianLaw J) / M ^ 2 := by
      simp only [majorant, integral_div]
      rw [integral_finsetSum _ fun η _ ↦ hInt η]
    _ ≤ (∑ _ : K, (Real.pi / 2) ^ Fintype.card V) / M ^ 2 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun η _ ↦ (phaseGaussianWeight_reciprocal_moment restrict η).2.2)
        (sq_nonneg M)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hM]
      change M * _ / M ^ 2 = _
      field_simp

/-- Finite-volume bound from the Gaussian product law and double layer. -/
theorem phaseGaussian_averageSqrtSign (restrict : (v : V) → (E → Fin D) → J v)
    (hcover : ∀ x y, (∀ v, restrict v x = restrict v y) → x = y) (hD : 0 < D) :
    (∫ A, Real.sqrt (phaseGaussianSquaredNorm restrict A / phaseGaussianAbsolute restrict A)
      ∂phaseGaussianLaw J) ≤
      Real.pi ^ ((Fintype.card V : ℝ) / 2) * (D : ℝ) ^ (-(Fintype.card E : ℝ) / 2) := by
  obtain ⟨hz, hzMean⟩ := phaseGaussianSquaredNorm_moment restrict hcover
  obtain ⟨haPos, ha, haBound⟩ := phaseGaussianAbsolute_reciprocal_moment restrict hD
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  refine (phase_finite_graph_from_moments (phaseGaussianLaw J) _ _
    (ae_of_all _ (phaseGaussianSquaredNorm_nonneg restrict)) haPos hz ha
    (Fintype.card V) (Fintype.card E) hd hzMean haBound).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity), neg_div,
    Real.rpow_neg hd.le, div_eq_mul_inv,
    div_eq_mul_inv (Fintype.card V : ℝ), div_eq_mul_inv (Fintype.card E : ℝ),
    Real.rpow_natCast_mul Real.pi_pos.le, Real.rpow_natCast_mul hd.le, one_div]

/-- Tail bound on a finite labelled network with two bonds per site in aggregate. -/
theorem phaseGaussian_signTail (restrict : (v : V) → (E → Fin D) → J v)
    (hcover : ∀ x y, (∀ v, restrict v x = restrict v y) → x = y)
    (hc : Fintype.card E = 2 * Fintype.card V) (hD : 0 < D) :
    let γ := Real.log ((D : ℝ) ^ 2 / Real.pi)
    (phaseGaussianLaw J).real {A | phaseGaussianSquaredNorm restrict A / phaseGaussianAbsolute restrict A >
      Real.exp (-(γ * Fintype.card V) / 2)} ≤ Real.exp (-(γ * Fintype.card V) / 4) := by
  obtain ⟨hz, hzMean⟩ := phaseGaussianSquaredNorm_moment restrict hcover
  obtain ⟨haPos, ha, haBound⟩ := phaseGaussianAbsolute_reciprocal_moment restrict hD
  rw [hc] at hzMean haBound
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  exact phase_torus_tail_from_moments (phaseGaussianLaw J) _ _
    (ae_of_all _ (phaseGaussianSquaredNorm_nonneg restrict)) haPos
    (ae_of_all _ (phaseGaussianSquaredNorm_le_absolute restrict)) hz ha
    (Fintype.card V) hd hzMean haBound

end ProductLaw

section LabelledGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {D : ℕ}

/-- Virtual legs are labelled half-edges, so distinct bonds between the same sites stay distinct. -/
abbrev PhaseHalfEdge (endpoint : E × Bool → V) (v : V) :=
  {b : E × Bool // endpoint b = v}

private def phaseLabelledRestrict (endpoint : E × Bool → V) (v : V) (η : E → Fin D) :
    PhaseHalfEdge endpoint v → Fin D :=
  fun b ↦ η b.1.1

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem phaseLabelledRestrict_covers (endpoint : E × Bool → V) (x y : E → Fin D)
    (h : ∀ v, phaseLabelledRestrict endpoint v x = phaseLabelledRestrict endpoint v y) : x = y := by
  funext e
  exact congrFun (h (endpoint (e, false))) ⟨(e, false), rfl⟩

/-- Finite-graph phase cancellation with distinct bond labels, including parallel bonds. -/
theorem thmPhase_labelled (endpoint : E × Bool → V) (hD : 0 < D) :
    let restrict := phaseLabelledRestrict (D := D) endpoint
    (∫ A, Real.sqrt (phaseGaussianSquaredNorm restrict A / phaseGaussianAbsolute restrict A)
      ∂phaseGaussianLaw (fun v ↦ PhaseHalfEdge endpoint v → Fin D)) ≤
      Real.pi ^ ((Fintype.card V : ℝ) / 2) * (D : ℝ) ^ (-(Fintype.card E : ℝ) / 2) :=
  phaseGaussian_averageSqrtSign _ (phaseLabelledRestrict_covers endpoint) hD

end LabelledGraph

section FiniteGraph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def phaseGraphRestrict (v : V) (η : Edge G → Fin D) :
    Fin (Fintype.card (SiteIndex G D v)) :=
  Fintype.equivFin _ (atSite v η)

private theorem phaseGraphRestrict_covers (x y : Edge G → Fin D)
    (h : ∀ v, phaseGraphRestrict v x = phaseGraphRestrict v y) : x = y := by
  funext e
  exact congrFun ((Fintype.equivFin _).injective (h e.1.1)) ⟨e, Or.inl rfl⟩

/-- Sum of the moduli of the Gaussian PEPS's ket-bra bond assignments. -/
def phaseGraphAbsolute (A : gaussianGraphSamples G D 2) : ℝ :=
  phaseGaussianAbsolute phaseGraphRestrict A

/-- The original finite-graph phase bound for the TNLean graph PEPS. -/
theorem thmPhase (hD : 0 < D) :
    (∫ A, Real.sqrt (graphSquaredNorm (gaussianGraphRows A) / phaseGraphAbsolute A)
      ∂gaussianGraphLaw G D 2) ≤
      Real.pi ^ ((Fintype.card V : ℝ) / 2) * (D : ℝ) ^ (-(Fintype.card (Edge G) : ℝ) / 2) :=
  phaseGaussian_averageSqrtSign phaseGraphRestrict phaseGraphRestrict_covers hD

end FiniteGraph

section SquareTorus

variable {L D : ℕ} [NeZero L]

private def phaseTorusRestrict (v : TorusVertex L L)
    (η : TorusVertex L L ⊕ TorusVertex L L → Fin D) : TorusLegs (Fin D) :=
  (η (Sum.inr v), η (Sum.inl v), η (Sum.inr (v.1, v.2 - 1)), η (Sum.inl (v.1 - 1, v.2)))

omit [NeZero L] in
private theorem phaseTorusRestrict_covers (x y : TorusVertex L L ⊕ TorusVertex L L → Fin D)
    (h : ∀ v, phaseTorusRestrict v x = phaseTorusRestrict v y) : x = y := by
  funext b
  cases b with
  | inl v => exact congrArg (fun q : TorusLegs (Fin D) ↦ q.2.1) (h v)
  | inr v => exact congrArg (fun q : TorusLegs (Fin D) ↦ q.1) (h v)

private theorem phaseTorusSquaredNorm_eq_native (A : nativeTorusSamples L D 2) :
    phaseGaussianSquaredNorm phaseTorusRestrict A =
      nativeTorusSquaredNorm (nativeTorusGaussianRows A) := by
  unfold phaseGaussianSquaredNorm nativeTorusSquaredNorm
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [torusBondNetwork_one, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ (fun _ ↦ rfl)

/-- Sum of the moduli of the native square torus double-layer weights. -/
def phaseTorusAbsolute (A : nativeTorusSamples L D 2) : ℝ :=
  phaseGaussianAbsolute phaseTorusRestrict A

/-- The positive exponential rate and square-torus phase probability. -/
theorem thmPhase_torus (hD : 2 ≤ D) :
    let γ := Real.log ((D : ℝ) ^ 2 / Real.pi)
    0 < γ ∧ (nativeTorusLaw L D 2).real
      {A | nativeTorusSquaredNorm (nativeTorusGaussianRows A) / phaseTorusAbsolute A >
        Real.exp (-(γ * (L * L : ℕ)) / 2)} ≤ Real.exp (-(γ * (L * L : ℕ)) / 4) := by
  intro γ
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨Real.log_pos ((one_lt_div Real.pi_pos).2 (by nlinarith [Real.pi_lt_four])), ?_⟩
  have hc : Fintype.card (TorusVertex L L ⊕ TorusVertex L L) = 2 * Fintype.card (TorusVertex L L) := by
    rw [Fintype.card_sum, two_mul]
  have hV : Fintype.card (TorusVertex L L) = L * L := by
    simp [TNLean.PEPS.TorusVertex, ZMod.card]
  have hp := phaseGaussian_signTail phaseTorusRestrict phaseTorusRestrict_covers hc (by omega : 0 < D)
  simpa only [hV, phaseTorusSquaredNorm_eq_native, γ, phaseTorusAbsolute, nativeTorusLaw,
    phaseGaussianLaw] using hp

end SquareTorus

end

end PEPSProofs

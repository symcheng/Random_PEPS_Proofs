import PEPSProofs.CheckerboardDirectCavity
import PEPSProofs.CheckerboardDeletionIdentity

/-! Fractional moment of one exterior component in the direct expansion.
Only the activity is supported in S. The exterior density is integrated
with the simultaneous deletion term, without independent redraws. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

/-- The history has already been multiplied in, up to its uniform
physical factor. In particular the full measured ratio has power 1-s. -/
def term (H : Finset V) (y : H → Fin 2) (B S : Finset V) (v : V) (a : Fin 2) (s : ℝ)
    (z : gaussianGraphSamples G D 2) :=
  bornSupportExteriorDensity H y S z *
    (deletionSharpActivity 0 (history H y) B S v a z ^ s *
      weight H y B Finset.univ (Finset.univ \ closedSupportNeighborhood G S) s 1 z)

theorem weight_rpow (H : Finset V) (y : H → Fin 2) (B U T : Finset V)
    (s : ℝ) {l : ℝ} (hl : 0 < l) (z : gaussianGraphSamples G D 2) :
    weight H y B U T s l z ^ (1 / l) = weight H y B U T s 1 z := by
  have h : 0 ≤ 1 / l := by positivity
  rw [weight, ENNReal.mul_rpow_of_nonneg _ _ h, ENNReal.mul_rpow_of_nonneg _ _ h,
    factor_power _ _ _ _ _ _ h, factor_power _ _ _ _ _ _ h, factor_power _ _ _ _ _ _ h,
    weight, neg_mul, mul_assoc s, mul_assoc (1 - s), mul_one_div_cancel hl.ne']

theorem weighted_second (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hf : v ∉ H) :
    let T := deletionSharpActivity (G := G) (D := D) 0 (history H y) B S v a
    (∫⁻ z, bornSupportExteriorDensity H y S z * T z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) =
      ∫⁻ z, T z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2 := by
  intro T
  have h : history H y v = none := by simp [history, hf]
  have ht : Measurable T := deletionSharpActivity_measurable _ _ _ _ _ _
  rw [gaussianGraph_lintegral_mul_exterior_interior (closedSupportNeighborhood G S)
    (bornSupportExteriorDensity H y S) (fun z ↦ T z ^ (2 : ℕ))
    (bornSupportExteriorDensity_measurable H y S) (ht.pow_const _)
    (bornSupportExteriorDensity_congr_off hD (by decide) H y S) ?_,
    bornSupportExteriorDensity_lintegral hD (by decide), one_mul]
  intro x z hx
  have he := sharpRootActivity_agree (by norm_num : (0 : ℝ) < 1 / 2)
    (history H y) B S v a hv h (fun u hu ↦ hx u (Finset.mem_union_left _ hu))
  simp only [T, deletionSharpActivity, he]

theorem holder_le_one (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hf : v ∉ H) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l := 2 / (2 - s)
    let W := closedSupportNeighborhood G S
    let μ := gaussianGraphLaw G D 2
    (∫⁻ z, term H y B S v a s z ∂μ) ≤
      (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂μ) ^ (s / 2) *
      (∫⁻ z, bornSupportExteriorDensity H y S z *
        weight H y B Finset.univ (Finset.univ \ W) s l z ∂μ) ^ (1 / l) := by
  intro l W μ
  let E := bornSupportExteriorDensity (G := G) (D := D) H y S
  let T := deletionSharpActivity (G := G) (D := D) 0 (history H y) B S v a
  let R := weight (G := G) (D := D) H y B Finset.univ (Finset.univ \ W) s l
  have hl : 0 < l := (denseBath_holder_bounds hs₁).1
  have he : Measurable E := bornSupportExteriorDensity_measurable _ _ _
  have ht : Measurable (fun z ↦ T z ^ (2 : ℕ)) :=
    (deletionSharpActivity_measurable _ _ _ _ _ _).pow_const _
  have hr : Measurable R := weight_measurable _ _ _ _ _ _ _
  have hsum : s / 2 + 1 / l = 1 := by
    dsimp only [l]
    rw [one_div_div]
    ring
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ.withDensity E)
    ht.aemeasurable hr.aemeasurable (show 0 ≤ s / 2 by positivity) (by positivity) hsum
  have hprod : Measurable (fun z ↦ (T z ^ (2 : ℕ)) ^ (s / 2) * R z ^ (1 / l)) :=
    (ht.pow_const _).mul (hr.pow_const _)
  have heq : (∫⁻ z, E z * T z ^ (2 : ℕ) ∂μ) = ∫⁻ z, T z ^ (2 : ℕ) ∂μ :=
    weighted_second hD H y B S v a hv hf
  rw [lintegral_withDensity_eq_lintegral_mul μ he hprod,
      lintegral_withDensity_eq_lintegral_mul μ he ht,
      lintegral_withDensity_eq_lintegral_mul μ he hr] at h
  simp only [Pi.mul_apply, heq] at h
  refine le_trans (le_of_eq (lintegral_congr ?_)) h
  intro z
  dsimp only [term, T, E, R, W]
  rw [weight_rpow _ _ _ _ _ _ hl, ← ENNReal.rpow_natCast_mul,
    show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring]

/-- Preserve the strict fractional-moment interface used by the D ≥ 10 proof. -/
theorem holder (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hf : v ∉ H) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let W := closedSupportNeighborhood G S
    let μ := gaussianGraphLaw G D 2
    (∫⁻ z, term H y B S v a s z ∂μ) ≤
      (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂μ) ^ (s / 2) *
      (∫⁻ z, bornSupportExteriorDensity H y S z *
        weight H y B Finset.univ (Finset.univ \ W) s l z ∂μ) ^ (1 / l) := by
  exact holder_le_one hD H y B S v a hv hf hs hs₁.le

/-- Recombine the exterior density and the three ratios without ever
dividing by the marked activity, which may vanish. -/
theorem cancellation {x e t z b s : ℝ} (hx : 0 ≤ x) (he : 0 < e) (ht : 0 < t)
    (hz : 0 < z) (hb : 0 < b) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ENNReal.ofReal e * (ENNReal.ofReal x ^ s *
      (ENNReal.ofReal (t ^ (-s)) * ENNReal.ofReal (z ^ (-(1 : ℝ))) *
        ENNReal.ofReal (b ^ (1 - s)))) =
    ENNReal.ofReal (x * (e * (z⁻¹ * t⁻¹))) ^ s *
      ENNReal.ofReal (e * z⁻¹ * b) ^ (1 - s) := by
  have h := sub_nonneg.mpr hs₁
  rw [ENNReal.ofReal_rpow_of_nonneg hx hs,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h, Real.rpow_neg_one,
    Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, ← mul_assoc e,
    Real.mul_rpow hx (by positivity), Real.mul_rpow (by positivity : 0 ≤ e * z⁻¹) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ e * z⁻¹) hb.le]
  repeat' rw [← ENNReal.ofReal_mul (by positivity)]
  have heq : (e * z⁻¹) ^ s * (e * z⁻¹) ^ (1 - s) = e * z⁻¹ := by
    rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
  congr 1
  linear_combination - (x ^ s * t⁻¹ ^ s * b ^ (1 - s)) * heq

theorem term_eq (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S : Finset V)
    (v : V) (a : Fin 2) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ∀ᵐ z ∂gaussianGraphLaw G D 2,
      term H y B S v a s z =
        ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows z) 0 (history H y) B S v a) ^ s *
          ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) ^ (1 - s) := by
  have he : Finset.univ \ closedSupportNeighborhood G S = componentExterior G S := by
    change (closedSupportNeighborhood G S)ᶜ = _
    rw [← componentExterior_compl_eq_closedSupport (G := G) S, compl_compl]
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD (by decide : 1 < 2),
    gaussianGraph_bornDefect_ae_pos (G := G) hD (by decide : 2 ≠ 0) H y] with z hZ hF
  let F := partialContraction (bornDefectRows (gaussianGraphRows z) H y)
  let Z := partialContraction (gaussianGraphRows z)
  let T := componentExterior G S
  let U : Finset V := Finset.univ
  have full : F U / Z U = F T / Z T * (Z U / Z T)⁻¹ * (F U / F T) := by
    have h₁ : 0 < Z T := hZ T
    have h₂ : 0 < F T := hF T
    rw [inv_div]
    field_simp
  rw [term, he, weight_eq, sharpExteriorContribution, exteriorHistoryDensity,
    contraction_sharp_eq_bornDefect, contraction_empty_history]
  simp only [mul_one, Finset.inter_univ, bornSupportExteriorDensity, bornTiltWeight,
    deletionSharpActivity, contraction_empty_history, contraction_sharp_eq_bornDefect]
  rw [cancellation (abs_nonneg _) (div_pos (hF _) (hZ _))
    (div_pos (hF _) (hF _)) (div_pos (hZ _) (hZ _)) (div_pos (hF _) (hF _)) hs hs₁, ← full,
    inv_div, inv_div]

end PEPSProofs.ReadoutBorn.CheckerboardDirect

import PEPSProofs.ReadoutDeletionEightAngularIndependence
import Mathlib.Probability.Independence.Integration

/-! Radial independence and the two-copy Gaussian moment used for normalized patch norms. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder ComplexConjugate

/-- Any degree-zero observable is independent of the original sample's radius. -/
theorem radius_independent {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [MeasurableSpace B] {F : Sample J → B} (hm : Measurable F)
    (hs : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = F x) :
    IndepFun (fun x ↦ ‖x‖) F (law J) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hst htt
  let S := (fun x : Sample J ↦ ‖x‖) ⁻¹' s
  let T := F ⁻¹' t
  have hS : MeasurableSet S := continuous_norm.measurable hst
  have hT : MeasurableSet T := hm htt
  have h := gaussianLaw_radial_angular_lintegral (s.indicator 1) (T.indicator 1)
    (measurable_one.indicator hst) (measurable_one.indicator hT)
    (fun r hr x ↦ by
      have hp : r • x ∈ T ↔ x ∈ T := by change F (r • x) ∈ t ↔ F x ∈ t; rw [hs r hr]
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem (hp.mpr hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (mt hp.mp hx), Set.indicator_of_notMem hx])
  have he (x : Sample J) : s.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ = S.indicator 1 x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show ‖x‖ ∈ s from hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show ‖x‖ ∉ s from hx)]
  have hi (x : Sample J) : S.indicator (1 : Sample J → ℝ≥0∞) x * T.indicator 1 x =
      (S ∩ T).indicator 1 x := by
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [hx, hy, Set.indicator_of_notMem]
  simpa only [he, hi, lintegral_indicator_one hS, lintegral_indicator_one hT,
    lintegral_indicator_one (hS.inter hT)] using h

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Row (I : Type*) [Fintype I] := Sample (Fin 1 × I)

omit [DecidableEq I] in
theorem row_gram (i j : I) (x : Row I) :
    gaussianProbeMatrix x i j = coordinate (0, i) x * conj (coordinate (0, j) x) := by
  simp [gaussianProbeMatrix_apply, gaussianSiteEntry]

theorem raw_pair (i j k l : I) :
    let f := fun x : Row I ↦ gaussianProbeMatrix x i j * gaussianProbeMatrix x k l
    Integrable f (law (Fin 1 × I)) ∧
      (∫ x, f x ∂law (Fin 1 × I)) =
        (1 : Matrix I I ℂ) i j * (1 : Matrix I I ℂ) k l +
        (1 : Matrix I I ℂ) i l * (1 : Matrix I I ℂ) k j := by
  have hc (x : Row I) : gaussianProbeMatrix x k l =
      conj (coordinate (0, l) x * conj (coordinate (0, k) x)) := by
    rw [row_gram, map_mul, starRingEnd_self_apply, mul_comm]
  dsimp only
  simp_rw [hc, row_gram]
  refine ⟨integrable_coordinate_four _ _ _ _, ?_⟩
  rw [integral_coordinate_four_eq_pairings]
  simp [delta, Matrix.one_apply, eq_comm]

theorem raw_trace_sq :
    (∫ x : Row I, (gaussianProbeMatrix x).trace ^ 2 ∂law (Fin 1 × I)) =
      (Fintype.card I : ℂ) * (Fintype.card I + 1 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (raw_pair i i j j).1]
  simp_rw [integral_finsetSum _ fun j _ ↦ (raw_pair _ _ j j).1, (raw_pair _ _ _ _).2]
  simp [Matrix.one_apply, Finset.sum_add_distrib, mul_ite, eq_comm, mul_add]

variable [Nonempty I]

theorem row_trace_radius (x : Row I) :
    (gaussianProbeMatrix x).trace = ((‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by
  have h := gaussianWishartRadial_eq_norm_sq x
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [gaussianWishartRadial, Nat.cast_one, mul_one, ← div_div] at h
  exact Complex.ext ((div_left_inj' hn).mp h)
    (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef x).trace_nonneg).2.symm

theorem angular_integral (m : ℕ) {F G : Row I → ℂ}
    (hF : Measurable F) (hG : Integrable G (law (Fin 1 × I)))
    (hs : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = F x)
    (he : (fun x ↦ (gaussianProbeMatrix x).trace ^ m * F x) =ᵐ[law (Fin 1 × I)] G) :
    Integrable F (law (Fin 1 × I)) ∧
      (∫ x, G x ∂law (Fin 1 × I)) = (∫ x : Row I, (gaussianProbeMatrix x).trace ^ m ∂law (Fin 1 × I)) *
        ∫ x, F x ∂law (Fin 1 × I) := by
  let R (x : Row I) := (gaussianProbeMatrix x).trace ^ m
  have hr : Measurable R := by
    simp only [R, row_trace_radius]
    fun_prop
  have hind : IndepFun R F (law (Fin 1 × I)) := by
    simp only [R, row_trace_radius]
    exact (radius_independent hF hs).comp
      (φ := fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : ℂ) ^ m) (ψ := id) (by fun_prop) measurable_id
  have hn : ¬R =ᵐ[law (Fin 1 × I)] 0 := by
    intro hz
    obtain ⟨x, hx, hp⟩ := (hz.and (gaussianProbeMatrix_trace_re_ae_pos one_pos)).exists
    exact pow_ne_zero m (fun h ↦ hp.ne' (by rw [h, Complex.zero_re])) hx
  refine ⟨hind.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero
    (by simp [enorm_mul]) (hG.congr he.symm) hr.aestronglyMeasurable hF.aestronglyMeasurable hn, ?_⟩
  exact (integral_congr_ae he.symm).trans
    (hind.integral_fun_mul_eq_mul_integral hr.aestronglyMeasurable hF.aestronglyMeasurable)

omit [Nonempty I] [DecidableEq I] in
theorem measurable_direction (i j : I) :
    Measurable (fun x : Row I ↦ normalizedGaussianWishart x i j) := by
  simp only [normalizedGaussianWishart, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    row_gram, coordinate_apply]
  fun_prop

omit [Nonempty I] in
theorem rescale_direction {x : Row I} (hx : 0 < (gaussianProbeMatrix x).trace.re) (i j : I) :
    (gaussianProbeMatrix x).trace * normalizedGaussianWishart x i j = gaussianProbeMatrix x i j := by
  have he : ((gaussianProbeMatrix x).trace.re : ℂ) = (gaussianProbeMatrix x).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef x).trace_nonneg).2
  rw [normalizedGaussianWishart, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    he, mul_inv_cancel_left₀ (fun h ↦ hx.ne' (by rw [h, Complex.zero_re]))]

theorem direction_pair (i j k l : I) :
    let f := fun x : Row I ↦ normalizedGaussianWishart x i j * normalizedGaussianWishart x k l
    Integrable f (law (Fin 1 × I)) ∧
      (∫ x, f x ∂law (Fin 1 × I)) =
        ((1 : Matrix I I ℂ) i j * (1 : Matrix I I ℂ) k l +
          (1 : Matrix I I ℂ) i l * (1 : Matrix I I ℂ) k j) /
          ((Fintype.card I : ℂ) * (Fintype.card I + 1 : ℂ)) := by
  obtain ⟨hi, he⟩ := angular_integral 2 ((measurable_direction i j).mul (measurable_direction k l))
    (raw_pair i j k l).1 (fun r hr x ↦ by simp only [Pi.mul_apply, normalizedGaussianWishart_real_smul hr.ne']) (by
      filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := I) one_pos] with x hx
      simp only [Pi.mul_apply]
      rw [sq, mul_mul_mul_comm, rescale_direction hx, rescale_direction hx])
  rw [raw_trace_sq, (raw_pair i j k l).2] at he
  refine ⟨hi, (eq_div_iff ?_).mpr ((mul_comm _ _).trans he.symm)⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (by exact_mod_cast Nat.succ_ne_zero (Fintype.card I))

theorem direction_mean (i j : I) :
    let f := fun x : Row I ↦ normalizedGaussianWishart x i j
    Integrable f (law (Fin 1 × I)) ∧
      (∫ x, f x ∂law (Fin 1 × I)) = (1 : Matrix I I ℂ) i j / (Fintype.card I : ℂ) := by
  have he : (fun x : Row I ↦ normalizedGaussianWishart x i j) =ᵐ[law (Fin 1 × I)]
      fun x ↦ ∑ k, normalizedGaussianWishart x i j * normalizedGaussianWishart x k k := by
    filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := I) one_pos] with x hx
    rw [← Finset.mul_sum, show (∑ k, normalizedGaussianWishart x k k) = 1 from
      normalizedGaussianWishart_trace x hx, mul_one]
  have hi (k : I) := (direction_pair i j k k).1
  refine ⟨(integrable_finsetSum _ (fun k _ ↦ hi k)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ fun k _ ↦ hi k]
  simp_rw [(direction_pair i j _ _).2, ← Finset.sum_div]
  have hn : (Fintype.card I + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card I)
  simp [Matrix.one_apply, Finset.sum_add_distrib, mul_ite, eq_comm]
  split_ifs <;> field_simp
  simp

end PEPSProofs.AmplitudeFinitePowers

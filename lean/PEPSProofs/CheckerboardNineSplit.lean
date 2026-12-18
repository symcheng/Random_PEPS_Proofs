import PEPSProofs.CheckerboardDirectHolder
import PEPSProofs.ReadoutDeletionNearHalfHolder

/-! Split the two inverse ratios at the boundary of the core. Both use the same Gaussian sample. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor weight term)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

theorem density_cs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E A B : Ω → ℝ≥0∞) (hE : Measurable E) (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ z, E z * (A z * B z) ∂μ) ≤
      ((∫⁻ z, E z * A z ^ (2 : ℕ) ∂μ) * (∫⁻ z, E z * B z ^ (2 : ℕ) ∂μ)) ^ (1 / 2 : ℝ) := by
  have h := readout_nearHalf_leafHolder (μ.withDensity E) A B hA hB
  have hab : Measurable (fun z ↦ A z * B z) := hA.mul hB
  rw [lintegral_withDensity_eq_lintegral_mul μ hE hab,
    lintegral_withDensity_eq_lintegral_mul μ hE (hA.pow_const _),
    lintegral_withDensity_eq_lintegral_mul μ hE (hB.pow_const _)] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact h

/-- Product of the two integrals, with the same unnormalized exterior density in each. -/
def inversePair (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (H : Finset V) (y : H → Fin 2)
    (B U T : Finset V) (q : ℝ) :=
  (∫⁻ z, E z * factor H y B U T q z ∂gaussianGraphLaw G D 2) *
    (∫⁻ z, E z * factor ∅ (fun _ ↦ (0 : Fin 2)) Finset.univ U T q z ∂gaussianGraphLaw G D 2)

theorem ratio_cs (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (H : Finset V) (y : H → Fin 2) (B U T : Finset V) (q : ℝ) :
    (∫⁻ z, E z * weight H y B U T 1 q z ∂gaussianGraphLaw G D 2) ≤
      inversePair E H y B U T (q * 2) ^ (1 / 2 : ℝ) := by
  let A := factor (G := G) (D := D) H y B U T q
  let Z := factor (G := G) (D := D) ∅ (fun _ ↦ (0 : Fin 2)) Finset.univ U T q
  have ha : Measurable A := bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _
  have hz : Measurable Z := bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _
  have h := density_cs (gaussianGraphLaw G D 2) E A Z hE ha hz
  have he (z : gaussianGraphSamples G D 2) :
      weight H y B U T 1 q z = A z * Z z := by
    rw [weight, one_mul, sub_self, zero_mul, neg_zero,
      CheckerboardDirect.factor_eq H y Finset.univ U T 0]
    simp [A, Z]
  have hs (K : Finset V) (a : K → Fin 2) (X : Finset V) (z : gaussianGraphSamples G D 2) :
      factor K a X U T q z ^ (2 : ℕ) = factor K a X U T (q * 2) z := by
    simpa using CheckerboardDirect.factor_power K a X U T q (by norm_num : (0 : ℝ) ≤ 2) z
  simp only [A, Z, hs] at h
  simp only [he, inversePair]
  exact h

theorem core_cs (E A : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (ha : Measurable A) (H : Finset V) (y : H → Fin 2) (B U : Finset V)
    (hind : (∫⁻ z, E z * A z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) =
      (∫⁻ z, E z ∂gaussianGraphLaw G D 2) * (∫⁻ z, A z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2))
    {a : ℝ≥0∞} (hc : inversePair E H y B Finset.univ U 4 ≤
      a ^ (4 : ℕ) * (∫⁻ z, E z ∂gaussianGraphLaw G D 2) ^ (2 : ℕ)) :
    (∫⁻ z, E z * (A z * weight H y B Finset.univ U 1 1 z) ∂gaussianGraphLaw G D 2) ≤
      (∫⁻ z, A z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) ^ (1 / 2 : ℝ) *
        (a * (∫⁻ z, E z ∂gaussianGraphLaw G D 2)) := by
  have h := density_cs (gaussianGraphLaw G D 2) E A (weight H y B Finset.univ U 1 1) hE ha
    (CheckerboardDirect.weight_measurable _ _ _ _ _ _ _)
  have hq := ratio_cs E hE H y B Finset.univ U 2
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hq
  have he (z : gaussianGraphSamples G D 2) :
      weight H y B Finset.univ U 1 1 z ^ (2 : ℕ) = weight H y B Finset.univ U 1 2 z := by
    rw [← CheckerboardDirect.weight_rpow H y B Finset.univ U 1 (by norm_num : (0 : ℝ) < 2) z,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [he, hind] at h
  refine h.trans ((ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hq.trans
    (ENNReal.rpow_le_rpow hc (by norm_num)))) (by norm_num)).trans_eq ?_)
  have hc' (x : ℝ≥0∞) : (x ^ (4 : ℕ)) ^ (1 / 2 : ℝ) = x ^ (2 : ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hs (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg (a ^ (4 : ℕ)) _ (by norm_num), hc', hs,
    mul_comm _ (∫⁻ z, A z ^ (2 : ℕ) ∂gaussianGraphLaw G D 2),
    mul_assoc, mul_left_comm _ (a ^ (2 : ℕ)), ← sq, ← mul_pow,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs]

theorem leaf_cs (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (H : Finset V) (y : H → Fin 2) (B U T : Finset V)
    {b : ℝ≥0∞} (hl : inversePair E H y B U T 2 ≤ b ^ (2 : ℕ)) :
    (∫⁻ z, E z * weight H y B U T 1 1 z ∂gaussianGraphLaw G D 2) ≤ b := by
  have h := ratio_cs E hE H y B U T 1
  rw [one_mul] at h
  refine h.trans ((ENNReal.rpow_le_rpow hl (by norm_num)).trans_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The leaf ratio stays inside the density for both core moments. -/
def leafDensity (H : Finset V) (y : H → Fin 2) (B S C : Finset V)
    (z : gaussianGraphSamples G D 2) :=
  bornSupportExteriorDensity H y S z *
    weight H y B (Finset.univ \ C) (Finset.univ \ closedSupportNeighborhood G S) 1 1 z

/-- Bounds on the two pairs of integrals, before taking roots. -/
def Paired (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (H : Finset V) (y : H → Fin 2) (B S C : Finset V) (a b : ℝ≥0∞) : Prop :=
  let F := leafDensity (G := G) (D := D) H y B S C
  let E := bornSupportExteriorDensity (G := G) (D := D) H y S
  inversePair F H y B Finset.univ (Finset.univ \ C) 4 ≤
    a ^ (4 : ℕ) * (∫⁻ z, F z ∂gaussianGraphLaw G D 2) ^ (2 : ℕ) ∧
  inversePair E H y B (Finset.univ \ C) (Finset.univ \ closedSupportNeighborhood G S) 2 ≤
    b ^ (2 : ℕ)

theorem leaf_exterior (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S C : Finset V)
    (hC : C ⊆ closedSupportNeighborhood G S) (x z : gaussianGraphSamples G D 2)
    (hx : ∀ u ∉ C, x u = z u) :
    leafDensity H y B S C x = leafDensity H y B S C z := by
  have he := bornSupportExteriorDensity_congr_off hD (by decide) H y S x z
    (fun u hu ↦ hx u (fun h ↦ hu (hC h)))
  have hw := CheckerboardDirect.weight_congr H y B (Finset.univ \ C)
    (Finset.univ \ closedSupportNeighborhood G S) 1 1 (Finset.sdiff_subset_sdiff_right _ hC) x z
    (fun u hu ↦ hx u (Finset.mem_sdiff.mp hu).2)
  exact congrArg₂ (· * ·) he hw

theorem split_term (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S C : Finset V)
    (v : V) (i : Fin 2) :
    let F := leafDensity (G := G) (D := D) H y B S C
    let A := deletionSharpActivity (G := G) (D := D) 0 (history H y) B S v i
    (∫⁻ z, term H y B S v i 1 z ∂gaussianGraphLaw G D 2) =
      ∫⁻ z, F z * (A z * weight H y B Finset.univ (Finset.univ \ C) 1 1 z)
        ∂gaussianGraphLaw G D 2 := by
  intro F A
  refine lintegral_congr_ae ?_
  filter_upwards [CheckerboardDirect.weight_mul_ae (G := G) hD (by decide) H y B Finset.univ
    (Finset.univ \ C) (Finset.univ \ closedSupportNeighborhood G S) 1 1] with z hz
  simp only [term, ENNReal.rpow_one, hz, F, leafDensity, A]
  rw [← mul_assoc (deletionSharpActivity _ _ _ _ _ _ z), mul_comm (_ * _) _, mul_assoc]

theorem paired_bound (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B S C : Finset V)
    (hS : S ⊆ C) (hC : C ⊆ closedSupportNeighborhood G S)
    (v : V) (i : Fin 2) (hv : v ∈ S) (hf : v ∉ H)
    {a b : ℝ≥0∞} (hp : Paired G D H y B S C a b) :
    (∫⁻ z, term H y B S v i 1 z ∂gaussianGraphLaw G D 2) ≤
      (∫⁻ z, deletionSharpActivity 0 (history H y) B S v i z ^ (2 : ℕ)
        ∂gaussianGraphLaw G D 2) ^ (1 / 2 : ℝ) * (a * b) := by
  let F := leafDensity (G := G) (D := D) H y B S C
  let A := deletionSharpActivity (G := G) (D := D) 0 (history H y) B S v i
  have hm : Measurable F := (bornSupportExteriorDensity_measurable _ _ _).mul
    (CheckerboardDirect.weight_measurable _ _ _ _ _ _ _)
  have ha : Measurable A := deletionSharpActivity_measurable _ _ _ _ _ _
  have he := gaussianGraph_lintegral_mul_exterior_interior C F (fun z ↦ A z ^ (2 : ℕ))
    hm (ha.pow_const _) (leaf_exterior hD H y B S C hC) (by
      intro x z hx
      have h : history H y v = none := by simp [history, hf]
      have hA := sharpRootActivity_agree (by norm_num : (0 : ℝ) < 1 / 2)
        (history H y) B S v i hv h (fun u hu ↦ hx u (hS hu))
      simp only [A, deletionSharpActivity, hA])
  rw [split_term hD H y B S C v i]
  refine (core_cs F A hm ha H y B (Finset.univ \ C) he hp.1).trans ?_
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (leaf_cs _ (bornSupportExteriorDensity_measurable _ _ _)
    H y B _ _ hp.2))

end PEPSProofs.ReadoutBorn.CheckerboardNine

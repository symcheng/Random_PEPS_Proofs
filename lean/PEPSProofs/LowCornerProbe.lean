import PEPSProofs.CheckerboardWardJointGram
import PEPSProofs.GaussianDeletionMatrix
import PEPSProofs.LowCornerTypes

/-! Inverse moments for normalized Gaussian deletion at both endpoint profiles.
The same denominator is used for the signal and for the ambient density. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn

variable {I : Type*} [Fintype I] {k : ℕ}

abbrev RowProbe (k : ℕ) (I : Type*) := (Fin k × I) × (Fin k × I) → ℂ

def balanced (keep : Bool) (C : RowProbe k I) : Prop :=
  if keep then ∀ i, ∑ r, C ((r, i), (r, i)) = 0
  else ∑ q, C (q, q) = 0

theorem balanced_trace (keep : Bool) (C : RowProbe k I) (hc : balanced keep C) :
    ∑ q, C (q, q) = 0 := by
  cases keep
  · exact hc
  change ∀ i, ∑ r, C ((r, i), (r, i)) = 0 at hc
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_eq_zero fun i _ ↦ hc i

theorem row_gram (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (C : RowProbe k I)
    (hc : balanced true C) {t : ℝ} (ht : 0 ≤ t) :
    cbWardGram (cbWardDeficit (fun q : Fin k × I ↦ u q.2) t) C ≤ cbWardSize C := by
  let e := fun q : Fin k × I ↦ u q.2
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

theorem joint_le (hk : 6 ≤ k) {P : ℝ} (hp : 0 ≤ P) (hp' : P ≤ (k : ℝ)⁻¹) :
    cbWardJointCoeff k P ≤ 1 + 2 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold cbWardJointCoeff
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity : 0 < 1 + P), div_eq_mul_inv]
  linarith only [hp']

theorem probe_gram (hk : 6 ≤ k) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ q : Fin k × I, u q.2 = 1)
    {P : ℝ} (hP : ∑ q : Fin k × I, u q.2 ^ 2 = P) (hp : P ≤ (k : ℝ)⁻¹)
    (keep : Bool) (C : RowProbe k I) (hc : balanced keep C) :
    let Y := checkerboardGaussianRayReadout (fun q : Fin k × I ↦ u q.2)
    let w := fun g ↦ (Y g ^ 2)⁻¹
    Integrable (fun g ↦ cbWardSignal C g * w g) (law (Fin k × I)) ∧
    (∫ g, cbWardSignal C g * w g ∂law (Fin k × I)) ≤
      (if keep then 1 else 1 + 2 / (k : ℝ)) * cbWardSize C * ∫ g, w g ∂law (Fin k × I) := by
  intro Y w
  have hC := balanced_trace keep C hc
  classical
  let e := fun q : Fin k × I ↦ u q.2
  obtain ⟨i, hi⟩ := (cbWard_purity_pos e hs hP).1
  obtain ⟨r, hr⟩ := cbWard_repeated u k i hi.ne'
  have hsub : Finset.univ.image r ⊆ Finset.univ.filter (fun j ↦ 0 < e j) := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_eq hi (hr k).symm⟩
  have hrank : 2 < (Finset.univ.filter (fun j ↦ 0 < e j)).card := by
    apply lt_of_lt_of_le _ (Finset.card_le_card hsub)
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
    omega
  have h := (cbWard_joint_gram e (fun q ↦ hu q.2) hs hrank hP (by omega : 0 < k)
    (cbWard_repeated u k) C hC).2.2
  refine ⟨h.1, ?_⟩
  have hsmall : P < 1 / 2 := hp.trans_lt (by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < k)))
  have he (q) : 0 ≤ e q := hu _
  have hn : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hw : Integrable w (law (Fin k × I)) := (cbWard_inverse_second e he hs hP hsmall).2.1
  have hw₀ : 0 ≤ᵐ[law (Fin k × I)] w := ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  cases keep
  · exact h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (joint_le hk (cbWard_purity_pos e hs hP).2.le hp) hn)
      (integral_nonneg_of_ae hw₀))
  rw [ite_eq_left rfl, one_mul]
  have hi := h.1
  have hi₀ : 0 ≤ᵐ[law (Fin k × I)] (fun g ↦ cbWardSignal C g * w g) :=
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
    (row_gram u hu C hc ht') (cbWard_density_nonneg e he ht').1)

def rowPair (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ) : RowProbe k I :=
  deletionRowCoefficient (fun r : Fin k × Fin k ↦ H r.2 r.1) (fun ij : I × I ↦ B ij.1 ij.2)

theorem row_size (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ) :
    cbWardSize (rowPair H B) = ‖H‖ ^ 2 * ‖B‖ ^ 2 / (k : ℝ) ^ 2 := by
  have hh : (∑ a : Fin k × Fin k, Complex.normSq (H a.2 a.1)) = ‖H‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    simp only [Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
  have hb : (∑ a : I × I, Complex.normSq (B a.1 a.2)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
  rw [← hh, ← hb]
  calc
    _ = ∑ a : (Fin k × Fin k) × (I × I),
        Complex.normSq (H a.1.2 a.1.1) * Complex.normSq (B a.2.1 a.2.2) / (k : ℝ) ^ 2 := by
      refine Fintype.sum_equiv (Equiv.prodProdProdComm (Fin k) I (Fin k) I) _ _ fun a ↦ ?_
      norm_num [rowPair, deletionRowCoefficient, Complex.normSq_mul, Complex.normSq_div,
        Equiv.prodProdProdComm, pow_two]
    _ = _ := by rw [← Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem row_balanced (keep : Bool) (H : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix I I ℂ) (ht : if keep then H.trace = 0 else B.trace = 0) :
    balanced keep (rowPair H B) := by
  cases keep
  · change B.trace = 0 at ht
    change (∑ q, rowPair H B (q, q)) = 0
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [rowPair, deletionRowCoefficient, ← Finset.sum_div, ← Finset.mul_sum]
    change H i i * B.trace / _ = 0
    rw [ht, mul_zero, zero_div]
  · change H.trace = 0 at ht
    change ∀ i, ∑ r, rowPair H B ((r, i), (r, i)) = 0
    intro i
    simp only [rowPair, deletionRowCoefficient, ← Finset.sum_div, ← Finset.sum_mul]
    change H.trace * B i i / _ = 0
    rw [ht, zero_mul, zero_div]


end PEPSProofs.LowCorner

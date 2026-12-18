import PEPSProofs.CheckerboardSevenGiftDimerSharpTaylor

/-! A cutoff for the inverse-cube Taylor remainder. The low-value tail
is controlled by a higher inverse moment, while the rest only uses
the eighth central moment. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff)

theorem inverseRemainder_cutoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (hPos : ∀ᵐ z ∂μ, 0 < X z)
    {d : ℝ} (hd : 0 < d) {k p : ℕ} (hk : 2 * k ≤ p)
    (hEight : Integrable (fun z ↦ (1 - X z) ^ 8) μ)
    (hSixteen : Integrable (fun z ↦ (1 - X z) ^ 16) μ)
    (hInverse : Integrable (fun z ↦ (X z ^ p)⁻¹) μ) :
    Integrable (fun z ↦ (1 - X z) ^ 8 * (X z ^ k)⁻¹) μ ∧
    (∫ z, (1 - X z) ^ 8 * (X z ^ k)⁻¹ ∂μ) ≤
      (d ^ k)⁻¹ * (∫ z, (1 - X z) ^ 8 ∂μ) +
        Real.sqrt ((∫ z, (1 - X z) ^ 16 ∂μ) *
          (d ^ (p - 2 * k) * (∫ z, (X z ^ p)⁻¹ ∂μ))) := by
  let f (z : Ω) := (1 - X z) ^ (8 : ℕ)
  let S : Set Ω := {z | X z < d}
  let g := S.indicator (fun z ↦ (X z ^ k)⁻¹)
  have hS : MeasurableSet S := measurableSet_lt hX measurable_const
  have hf : Measurable f := (measurable_const.sub hX).pow_const _
  have hg : Measurable g := (hX.pow_const _).inv.indicator hS
  have hfNN (z : Ω) : 0 ≤ f z := by unfold f; positivity
  have hgNN : 0 ≤ᵐ[μ] g := hPos.mono fun z hz ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg hz.le _)) _
  have hgSq : ∀ᵐ z ∂μ, g z ^ 2 ≤ d ^ (p - 2 * k) * (X z ^ p)⁻¹ := by
    filter_upwards [hPos] with z hz
    by_cases h : z ∈ S
    · have hzd : X z ≤ d := (show X z < d from h).le
      rw [show g z = (X z ^ k)⁻¹ from Set.indicator_of_mem h _]
      calc
        _ = X z ^ (p - 2 * k) * (X z ^ p)⁻¹ := by
          rw [inv_pow, ← pow_mul, Nat.mul_comm k 2]
          nth_rw 2 [show p = (p - 2 * k) + 2 * k by omega]
          rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz.ne'), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hzd _) (by positivity)
    · rw [show g z = 0 from Set.indicator_of_notMem h _, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hgSqInt : Integrable (fun z ↦ g z ^ 2) μ :=
    (hInverse.const_mul (d ^ (p - 2 * k))).mono_nonneg
      (hg.pow_const _).aestronglyMeasurable (ae_of_all _ fun z ↦ sq_nonneg _) hgSq
  have hfLp : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show (8 : ℕ) * 2 = 16 by decide] using hSixteen
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgSqInt
  have hCut : ∀ᵐ z ∂μ, f z * (X z ^ k)⁻¹ ≤ (d ^ k)⁻¹ * f z + f z * g z := by
    filter_upwards [hPos] with z hz
    by_cases h : z ∈ S
    · rw [show g z = (X z ^ k)⁻¹ from Set.indicator_of_mem h _]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hfNN z))
    · have hzd : d ≤ X z := le_of_not_gt h
      rw [show g z = 0 from Set.indicator_of_notMem h _, mul_zero, add_zero, mul_comm ((d ^ k)⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_le_inv₀ (by positivity) (by positivity) |>.mpr
        (pow_le_pow_left₀ hd.le hzd _)) (hfNN z)
  have hBoundInt : Integrable (fun z ↦ (d ^ k)⁻¹ * f z + f z * g z) μ :=
    (hEight.const_mul _).add (hfLp.integrable_mul hgLp)
  have hInverseNN : 0 ≤ᵐ[μ] (fun z ↦ f z * (X z ^ k)⁻¹) :=
    hPos.mono fun z hz ↦ mul_nonneg (hfNN z) (inv_nonneg.mpr (pow_nonneg hz.le _))
  have hInt : Integrable (fun z ↦ f z * (X z ^ k)⁻¹) μ :=
    hBoundInt.mono_nonneg (hf.mul (hX.pow_const _).inv).aestronglyMeasurable hInverseNN hCut
  refine ⟨hInt, (integral_mono_ae hInt hBoundInt hCut).trans ?_⟩
  have hfInt : Integrable f μ := hEight
  have hSum : (∫ z, (d ^ k)⁻¹ * f z + f z * g z ∂μ) =
      (∫ z, (d ^ k)⁻¹ * f z ∂μ) + (∫ z, f z * g z ∂μ) :=
    integral_add (hfInt.const_mul (d ^ k)⁻¹) (hfLp.integrable_mul hgLp)
  rw [hSum, integral_const_mul]
  apply (add_le_add_iff_left ((d ^ k)⁻¹ * ∫ z, f z ∂μ)).mpr
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hfNN) hgNN (by simpa using hfLp) (by simpa using hgLp)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hHolder
  refine hHolder.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg (fun _ ↦ sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  simp only [f, ← pow_mul, show (8 : ℕ) * 2 = 16 by decide]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ ↦ by positivity)
  simpa only [integral_const_mul] using integral_mono_ae hgSqInt (hInverse.const_mul _) hgSq

#print axioms inverseRemainder_cutoff

/-- Apply the eight-thirds Taylor bound with a single high inverse
moment controlling all three low-value remainder terms. -/
theorem inverse_eightThird_lintegral_le_of_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (hPos : ∀ᵐ z ∂μ, 0 < X z)
    {d : ℝ} (hd : 0 < d) {p : ℕ} (hp : 6 ≤ p)
    (C : ℕ → ℝ) (B : ℝ)
    (hCenter : ∀ j ≤ 16, Integrable (fun z ↦ (1 - X z) ^ j) μ ∧
      (∫ z, (1 - X z) ^ j ∂μ) = C j)
    (hInverse : Integrable (fun z ↦ (X z ^ p)⁻¹) μ)
    (hB : (∫ z, (X z ^ p)⁻¹ ∂μ) ≤ B) :
    let tail (k : ℕ) := (d ^ k)⁻¹ * C 8 + Real.sqrt (C 16 * (d ^ (p - 2 * k) * B))
    (∫⁻ z, ENNReal.ofReal (X z ^ (-(8 / 3 : ℝ))) ∂μ) ≤ ENNReal.ofReal
      ((∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * C j) +
        (4 / 5 : ℝ) * (tail 3 + 8 * tail 2 + 36 * tail 1)) := by
  let T (z : Ω) := ∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - X z) ^ j
  let r (k : ℕ) (z : Ω) := (1 - X z) ^ 8 * (X z ^ k)⁻¹
  let R (z : Ω) := r 3 z + 8 * r 2 z + 36 * r 1 z
  have hC₀ : 0 ≤ C 16 := (hCenter 16 (by decide)).2 ▸ integral_nonneg (fun _ ↦ by positivity)
  have hTail (k : ℕ) (hk : k ≤ 3) : Integrable (r k) μ ∧
      (∫ z, r k z ∂μ) ≤ (d ^ k)⁻¹ * C 8 + Real.sqrt (C 16 * (d ^ (p - 2 * k) * B)) := by
    have h := inverseRemainder_cutoff μ hX hPos hd (by omega : 2 * k ≤ p)
      (hCenter 8 (by decide)).1 (hCenter 16 (by decide)).1 hInverse
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(hCenter 8 (by decide)).2, (hCenter 16 (by decide)).2]
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hB (pow_nonneg hd.le _)) hC₀))
  have h3 := hTail 3 le_rfl
  have h2 := hTail 2 (by decide)
  have h1 := hTail 1 (by decide)
  have hTerm (j : ℕ) (hj : j ∈ Finset.range 8) :
      Integrable (fun z ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - X z) ^ j) μ :=
    (hCenter j (by have := Finset.mem_range.mp hj; omega)).1.const_mul _
  have hT : Integrable T μ := integrable_finsetSum _ hTerm
  have hTInt : (∫ z, T z ∂μ) = ∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * C j := by
    unfold T
    rw [integral_finsetSum _ hTerm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, (hCenter j (by have := Finset.mem_range.mp hj; omega)).2]
  have hR₂ : Integrable (fun z ↦ r 3 z + 8 * r 2 z) μ := h3.1.add (h2.1.const_mul _)
  have hR : Integrable R μ := hR₂.add (h1.1.const_mul _)
  have hRInt : (∫ z, R z ∂μ) = (∫ z, r 3 z ∂μ) + 8 * (∫ z, r 2 z ∂μ) + 36 * (∫ z, r 1 z ∂μ) := by
    unfold R
    rw [integral_add hR₂ (h1.1.const_mul (36 : ℝ)),
      integral_add h3.1 (h2.1.const_mul (8 : ℝ)), integral_const_mul, integral_const_mul]
  have hRest : Integrable (fun z ↦ T z + (4 / 5 : ℝ) * R z) μ := hT.add (hR.const_mul _)
  have hLe : ∀ᵐ z ∂μ, X z ^ (-(8 / 3 : ℝ)) ≤ T z + (4 / 5 : ℝ) * R z := by
    filter_upwards [hPos] with z hz
    have ht := inverse_eightThird_le_taylor_eight_sharp hz
    change X z ^ (-(8 / 3 : ℝ)) ≤ T z + (4 / 5 : ℝ) *
      ((1 - X z) ^ 8 * ((X z ^ 3)⁻¹ + 8 * (X z ^ 2)⁻¹ + 36 * (X z)⁻¹)) at ht
    refine ht.trans_eq ?_
    simp only [R, r, pow_one]
    ring
  have hNN : ∀ᵐ z ∂μ, 0 ≤ X z ^ (-(8 / 3 : ℝ)) :=
    hPos.mono fun _ hz ↦ Real.rpow_nonneg hz.le _
  have hInv : Integrable (fun z ↦ X z ^ (-(8 / 3 : ℝ))) μ :=
    hRest.mono_nonneg (hX.pow_const _).aestronglyMeasurable hNN hLe
  rw [← ofReal_integral_eq_lintegral_ofReal hInv hNN]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono_ae hInv hRest hLe).trans ?_
  rw [integral_add hT (hR.const_mul (4 / 5 : ℝ)), integral_const_mul, hTInt, hRInt]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add h3.2 (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0 : ℝ) ≤ 8)))
    (mul_le_mul_of_nonneg_left h1.2 (by norm_num : (0 : ℝ) ≤ 36))) (by norm_num : (0 : ℝ) ≤ 4 / 5))

#print axioms inverse_eightThird_lintegral_le_of_cutoff

end PEPSProofs.ReadoutBorn.SevenGiftCertificate

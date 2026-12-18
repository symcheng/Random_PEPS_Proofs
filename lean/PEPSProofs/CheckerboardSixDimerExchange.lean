import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBounds
import PEPSProofs.ReadoutDeletionEightDimerInverseMoments

/-! The exchanged-end inverse angular moment for the six-row dimer in
ext:thm:checkerboardsixthree. The first endpoint has only six rows, so
its own sixth inverse Beta moment cannot be used. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal Kronecker MatrixOrder ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate
open EightDimerCertificate (dimerBetaBound inverseAngular_le_dimerBetaBound)

/-- Put the larger white endpoint second in the Beta comparison. -/
theorem sixDimer_beta_lintegral {b m : ℕ} (hb : m < b) :
    (∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ z : Sample (Fin 6 × Fin 6),
      ENNReal.ofReal (gaussianWishartAngular z w ^ (-(m : ℝ)))
        ∂law (Fin 6 × Fin 6) ∂law (Fin b × Fin 6)) ≤ ENNReal.ofReal (dimerBetaBound b m : ℝ) := by
  let g (z : Sample (Fin 6 × Fin 6) × Sample (Fin b × Fin 6)) :=
    (gaussianWishartAngular z.1 z.2 ^ m)⁻¹
  have hg : Measurable g := (measurable_gaussianWishartAngular.pow_const _).inv
  have hI := inverseAngular_le_dimerBetaBound (by decide : 0 < 6) hb
  have hPos := gaussianWishartAngular_ae_pos (I := Fin 6) (by decide : 0 < 6) (Nat.zero_lt_of_lt hb)
  have hNN : 0 ≤ᵐ[(law (Fin 6 × Fin 6)).prod (law (Fin b × Fin 6))] g :=
    hPos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have h := ENNReal.ofReal_le_ofReal hI.2
  rw [ofReal_integral_eq_lintegral_ofReal hI.1 hNN,
    lintegral_prod_symm _ hg.ennreal_ofReal.aemeasurable] at h
  simpa only [Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast] using h

/-- The second option of shifted_inverse_even, before multiplying by
the shift to the power m. K is the product of the donated dimensions. -/
def sixDimerExchangeQ (b K m : ℕ) : ℚ :=
  integerInverseRadialQ 36 m / integerInverseRadialQ (36 * K) m * dimerBetaBound b m

/-- Any fixed donated density is allowed, including a product of two
two-column densities. The recipient radius has shape 36 K. -/
theorem sixDimer_fixed_exchange {b K m : ℕ} (hb : m < b) (hK : 0 < K) (hm : m < 36)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : B.PosSemidef) (ht : B.trace = 1) :
    (∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ x : Sample (Fin 6 × (Fin 6 × Fin K)),
      ENNReal.ofReal (recipientAngle (normalizedGaussianWishart w ⊗ₖ B) x ^ (-(m : ℝ)))
        ∂law (Fin 6 × (Fin 6 × Fin K)) ∂law (Fin b × Fin 6)) ≤
      ENNReal.ofReal (sixDimerExchangeQ b K m : ℝ) := by
  let r := integerInverseRadial 36 m / integerInverseRadial (36 * K) m
  let J (w : Sample (Fin b × Fin 6)) := ∫⁻ z : Sample (Fin 6 × Fin 6),
    ENNReal.ofReal (gaussianWishartAngular z w ^ (-(m : ℝ))) ∂law (Fin 6 × Fin 6)
  have hDrop : (∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ x : Sample (Fin 6 × (Fin 6 × Fin K)),
      ENNReal.ofReal (recipientAngle (normalizedGaussianWishart w ⊗ₖ B) x ^ (-(m : ℝ)))
        ∂law (Fin 6 × (Fin 6 × Fin K)) ∂law (Fin b × Fin 6)) ≤
      ∫⁻ w, ENNReal.ofReal r * J w ∂law (Fin b × Fin 6) := by
    apply lintegral_mono_ae
    filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) (Nat.zero_lt_of_lt hb)] with w hw
    simpa only [r, J, ← Nat.mul_assoc, Nat.reduceMul] using
      recipientAngle_inverse_exchange_conditional (by decide : 0 < 6) (by decide : 0 < 6) hK
        (show m < 6 * 6 from hm) w hw B hB ht
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hDrop
  refine hDrop.trans ((mul_le_mul' le_rfl (sixDimer_beta_lintegral hb)).trans_eq ?_)
  have hFull : m < 36 * K := hm.trans_le (Nat.le_mul_of_pos_right _ hK)
  have hr : 0 ≤ r := by
    unfold r
    rw [integerInverseRadial_eq_cast hm, integerInverseRadial_eq_cast hFull]
    unfold integerInverseRadialQ
    positivity
  rw [← ENNReal.ofReal_mul hr]
  unfold r sixDimerExchangeQ
  rw [integerInverseRadial_eq_cast hm, integerInverseRadial_eq_cast hFull, Rat.cast_mul, Rat.cast_div]

private theorem sixDimer_scale (m : ℕ) (c : ℚ) (hc : 0 < (c : ℝ)) (v : ℝ) :
    ENNReal.ofReal (((v / (c : ℝ)) ^ m)⁻¹) =
      ENNReal.ofReal ((c : ℝ) ^ m) * ENNReal.ofReal (v ^ (-(m : ℝ))) := by
  rw [div_pow, inv_div, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]

/-- Integrate the conditional comparison over independent donations
and scale by the positive Taylor center, as in shifted_inverse_even. -/
theorem sixDimer_shifted_inverse_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {b K m : ℕ}
    (hb : m < b) (hK : 0 < K) (hm : m < 36)
    (B : Ω → Matrix (Fin K) (Fin K) ℂ)
    (hB : ∀ᵐ y ∂μ, (B y).PosSemidef ∧ (B y).trace = 1) (c : ℚ) (hc : 0 < c) :
    (∫⁻ y, ∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ x : Sample (Fin 6 × (Fin 6 × Fin K)),
      ENNReal.ofReal (((recipientAngle (normalizedGaussianWishart w ⊗ₖ B y) x / (c : ℝ)) ^ m)⁻¹)
        ∂law (Fin 6 × (Fin 6 × Fin K)) ∂law (Fin b × Fin 6) ∂μ) ≤
      ENNReal.ofReal ((c ^ m * sixDimerExchangeQ b K m : ℚ) : ℝ) := by
  have hc' : 0 < (c : ℝ) := Rat.cast_pos.mpr hc
  simp_rw [sixDimer_scale m c hc', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [Rat.cast_mul, Rat.cast_pow, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' le_rfl
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (sixDimerExchangeQ b K m : ℝ)) ?_).trans_eq ?_
  · filter_upwards [hB] with y hy
    exact sixDimer_fixed_exchange hb hK hm _ hy.1 hy.2
  · simp

/-- The two donated matrices stay independent. Flatten their product
basis to the four columns used by the recipient. -/
abbrev SixDimerGift := Sample (Fin 6 × Fin 2)

def sixDimerGiftPair (y : SixDimerGift × SixDimerGift) : Matrix (Fin 4) (Fin 4) ℂ :=
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  (normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2).submatrix e.symm e.symm

theorem sixDimerGiftPair_density :
    ∀ᵐ y ∂(law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2)),
      (sixDimerGiftPair y).PosSemidef ∧ (sixDimerGiftPair y).trace = 1 := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  have h := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 6)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with y h₁ h₂
  let A := normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2
  refine ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr
    ((normalizedGaussianWishart_posSemidef y.1).kronecker (normalizedGaussianWishart_posSemidef y.2)), ?_⟩
  have hTrace : (sixDimerGiftPair y).trace = A.trace := e.symm.sum_comp (fun i ↦ A i i)
  rw [hTrace]
  simp only [A, Matrix.trace_kronecker, normalizedGaussianWishart_trace y.1 h₁,
    normalizedGaussianWishart_trace y.2 h₂, one_mul]

/-- Inverse moments of the shifted angle with zero, one, or two
donated directions. The white draw is integrated outside the recipient. -/
def sixDimerShiftedMoment (b m : ℕ) (c : ℚ) (gifts : Fin 3) : ℝ≥0∞ :=
  match gifts with
  | 0 =>
      ∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ z : Sample (Fin 6 × Fin 6),
        ENNReal.ofReal (((gaussianWishartAngular z w / (c : ℝ)) ^ m)⁻¹)
          ∂law (Fin 6 × Fin 6) ∂law (Fin b × Fin 6)
  | 1 =>
      ∫⁻ y : SixDimerGift, ∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ x : Sample (Fin 6 × (Fin 6 × Fin 2)),
        ENNReal.ofReal (((recipientAngle (normalizedGaussianWishart w ⊗ₖ normalizedGaussianWishart y) x /
          (c : ℝ)) ^ m)⁻¹) ∂law (Fin 6 × (Fin 6 × Fin 2)) ∂law (Fin b × Fin 6) ∂law (Fin 6 × Fin 2)
  | _ =>
      ∫⁻ y, ∫⁻ w : Sample (Fin b × Fin 6), ∫⁻ x : Sample (Fin 6 × (Fin 6 × Fin 4)),
        ENNReal.ofReal (((recipientAngle (normalizedGaussianWishart w ⊗ₖ sixDimerGiftPair y) x /
          (c : ℝ)) ^ m)⁻¹) ∂law (Fin 6 × (Fin 6 × Fin 4)) ∂law (Fin b × Fin 6)
            ∂(law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))

theorem sixDimer_zero_gifts {b m : ℕ} (hb : m < b) (hm : m < 36) (c : ℚ) (hc : 0 < c) :
    sixDimerShiftedMoment b m c 0 ≤ ENNReal.ofReal ((c ^ m * sixDimerExchangeQ b 1 m : ℚ) : ℝ) := by
  have hc' : 0 < (c : ℝ) := Rat.cast_pos.mpr hc
  have hRad : 0 < integerInverseRadialQ 36 m := by
    have h : 0 < (36 - m).ascFactorial m := by
      rw [show 36 - m = 35 - m + 1 by omega]
      exact Nat.ascFactorial_pos _ _
    unfold integerInverseRadialQ
    positivity
  rw [sixDimerShiftedMoment, sixDimerExchangeQ, Nat.mul_one, div_self hRad.ne', one_mul,
    Rat.cast_mul, Rat.cast_pow, ENNReal.ofReal_mul (by positivity)]
  simp_rw [sixDimer_scale m c hc', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (sixDimer_beta_lintegral hb)

/-- All three donation counts use the same exchange price. -/
theorem sixDimer_moment_le {b m : ℕ} (hb : m < b) (hm : m < 36)
    (c : ℚ) (hc : 0 < c) (g : Fin 3) :
    sixDimerShiftedMoment b m c g ≤
      ENNReal.ofReal ((c ^ m * sixDimerExchangeQ b (2 ^ g.val) m : ℚ) : ℝ) := by
  fin_cases g
  · exact sixDimer_zero_gifts hb hm c hc
  · apply sixDimer_shifted_inverse_le (law (Fin 6 × Fin 2)) hb (by decide : 0 < 2) hm
      (fun y ↦ normalizedGaussianWishart y) _ c hc
    filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 6)] with y hy
    exact ⟨normalizedGaussianWishart_posSemidef y, normalizedGaussianWishart_trace y hy⟩
  · exact sixDimer_shifted_inverse_le _ hb (by decide : 0 < 4) hm
      sixDimerGiftPair sixDimerGiftPair_density c hc

/-- At a projected endpoint with a = D = 6, use the opposite endpoint's
b = p₀ 6^j columns. The sixth moment is admissible even for p₀ = 3, j = 1.
This bounds the compressed angular law, before the remaining Taylor and
radial estimates in ext:thm:checkerboardsixthree. -/
theorem sixDimer_sixth_inverse {p₀ j : ℕ} (hp : 3 ≤ p₀) (hj : 1 ≤ j)
    (c : ℚ) (hc : 0 < c) (g : Fin 3) :
    sixDimerShiftedMoment (p₀ * 6 ^ j) 6 c g ≤
      ENNReal.ofReal ((c ^ 6 * sixDimerExchangeQ (p₀ * 6 ^ j) (2 ^ g.val) 6 : ℚ) : ℝ) := by
  have hb : 3 * 6 ^ 1 ≤ p₀ * 6 ^ j := Nat.mul_le_mul hp (Nat.pow_le_pow_right (by decide) hj)
  exact sixDimer_moment_le (by omega) (by decide) c hc g

#print axioms sixDimer_fixed_exchange
#print axioms sixDimerGiftPair_density
#print axioms sixDimer_moment_le
#print axioms sixDimer_sixth_inverse

/-- The direct Beta option at a six-row recipient with 6 K columns.
It is available only at orders strictly below six. -/
def sixDimerDirectQ (K m : ℕ) : ℚ :=
  (EightDimerCertificate.falling (6 * (6 * K) - 1) m : ℚ) /
    (((6 * K) ^ m * EightDimerCertificate.falling 5 m : ℕ) : ℚ)

/-- The exact minimum used for the three inverse orders of the
shifted Taylor remainder. The admissible range is proved below. -/
def sixDimerRemainderQ (b K m : ℕ) (c : ℚ) : ℚ :=
  let exchange := sixDimerExchangeQ b K m
  c ^ m * (if m < 6 then min (sixDimerDirectQ K m) exchange else exchange)

/-- Both physical row counts (3 and 4), all three white exponents,
and zero, one or two gifts. Exchange wins each comparison at orders
two and four. At order six it is the only admissible option. -/
theorem sixDimer_exchange_min : ∀ (p : Fin 2) (j g r : Fin 3),
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let K := 2 ^ g.val
    let m := 2 * (3 - r.val)
    m < 6 → sixDimerExchangeQ b K m ≤ sixDimerDirectQ K m := by
  decide +kernel

/-- Each of the 54 inverse-moment entries for the six-row dimers
is valid for every positive rational Taylor center. -/
theorem sixDimer_shifted_table (p : Fin 2) (j g r : Fin 3) (c : ℚ) (hc : 0 < c) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let m := 2 * (3 - r.val)
    sixDimerShiftedMoment b m c g ≤
      ENNReal.ofReal (sixDimerRemainderQ b (2 ^ g.val) m c : ℝ) := by
  intro b m
  have hb : 3 * 6 ^ 1 ≤ b :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : m ≤ 6 := by unfold m; omega
  have h := sixDimer_moment_le (b := b) (m := m) (by omega) (by omega) c hc g
  unfold sixDimerRemainderQ
  dsimp only
  split
  · rename_i hlt
    rw [min_eq_right (sixDimer_exchange_min p j g r hlt)]
    exact h
  · exact h

#print axioms sixDimer_exchange_min
#print axioms sixDimer_shifted_table

end PEPSProofs.ReadoutBorn

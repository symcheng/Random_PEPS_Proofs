import PEPSProofs.CheckerboardSevenRetainedSender

/-! Two contracted Gaussian senders meeting the same singleton recipient. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D n m a : ℕ} {J K : Type*} [Fintype J] [Fintype K]

abbrev Joint (D : ℕ) := Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ

def left (E : Joint D →ₗ[ℝ] ℝ) (Y : Bond D) : Bond D →ₗ[ℝ] ℝ where
  toFun X := E (X ⊗ₖ Y)
  map_add' X X' := by rw [Matrix.add_kronecker, map_add]
  map_smul' c X := by rw [Matrix.smul_kronecker, map_smul]; rfl

def right (E : Joint D →ₗ[ℝ] ℝ) (X : Bond D) : Bond D →ₗ[ℝ] ℝ where
  toFun Y := E (X ⊗ₖ Y)
  map_add' Y Y' := by rw [Matrix.kronecker_add, map_add]
  map_smul' c Y := by rw [Matrix.kronecker_smul, map_smul]; rfl

theorem left_pos {E : Joint D →ₗ[ℝ] ℝ} (hE : ∀ M, M.PosSemidef → 0 ≤ E M)
    {Y : Bond D} (hY : Y.PosSemidef) (X : Bond D) (hX : X.PosSemidef) :
    0 ≤ left E Y X :=
  hE _ (hX.kronecker hY)

theorem right_pos {E : Joint D →ₗ[ℝ] ℝ} (hE : ∀ M, M.PosSemidef → 0 ≤ E M)
    {X : Bond D} (hX : X.PosSemidef) (Y : Bond D) (hY : Y.PosSemidef) :
    0 ≤ right E X Y :=
  hE _ (hX.kronecker hY)

theorem measurable_tensor {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Bond D}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun z ↦ X z ⊗ₖ Y z) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact hX.eval_matrix.mul hY.eval_matrix

def half (S : Sender D n J) (E : Joint D →ₗ[ℝ] ℝ) (r : ℝ)
    (x : Draw D n) (y : Sample (Leg D)) :=
  S.weight (dataGram x) * readoutInverseEnergy r (E (donorDensity y ⊗ₖ incoming S x))

theorem measurable_half (S : Sender D n J) (E : Joint D →ₗ[ℝ] ℝ) (r : ℝ) :
    Measurable (Function.uncurry (half S E r)) := by
  have hm : Measurable (fun z : Draw D n × Sample (Leg D) ↦
      donorDensity z.2 ⊗ₖ incoming S z.1) :=
    measurable_tensor (measurable_donor.comp measurable_snd)
      ((measurable_incoming S).comp measurable_fst)
  exact ((S.meas_weight.comp continuous_dataGram.measurable).comp measurable_fst).mul
    ((measurable_readoutInverseEnergy r).comp (E.continuous_of_finiteDimensional.measurable.comp hm))

theorem measurable_pair (E : Joint D →ₗ[ℝ] ℝ) (r : ℝ) :
    Measurable (fun y ↦ ∫⁻ z, readoutInverseEnergy r
      (E (donorDensity y ⊗ₖ donorDensity z)) ∂law (Leg D)) := by
  have hm : Measurable (pair (D := D)) :=
    measurable_tensor (measurable_donor.comp measurable_fst) (measurable_donor.comp measurable_snd)
  exact ((measurable_readoutInverseEnergy r).comp
    (E.continuous_of_finiteDimensional.measurable.comp hm)).lintegral_prod_right'

theorem half_bound (S : Sender D n J) (E : Joint D →ₗ[ℝ] ℝ)
    (hE : ∀ M, M.PosSemidef → 0 ≤ E M) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, ∫⁻ y, half S E r x y ∂law (Leg D) ∂law (Fin n × Leg D)) ≤
    cost S r * ∫⁻ y, ∫⁻ z, readoutInverseEnergy r (E (donorDensity y ⊗ₖ donorDensity z))
      ∂law (Leg D) ∂law (Leg D) := by
  rw [lintegral_lintegral_swap (measurable_half S E r).aemeasurable,
    ← lintegral_const_mul _ (measurable_pair E r)]
  exact lintegral_mono fun y ↦ sender_bound S hr (right E (donorDensity y))
    (right_pos hE (donor_pos y))

theorem first_bound (S : Sender D n J) (T : Sender D m K)
    (E : Joint D →ₗ[ℝ] ℝ) (hE : ∀ M, M.PosSemidef → 0 ≤ E M)
    {r : ℝ} (hr : 1 ≤ r) (t : Draw D m) :
    T.weight (dataGram t) * (∫⁻ x, S.weight (dataGram x) *
      readoutInverseEnergy r (E (incoming S x ⊗ₖ incoming T t)) ∂law (Fin n × Leg D)) ≤
    cost S r * ∫⁻ y, half T E r t y ∂law (Leg D) := by
  refine (mul_le_mul_right (sender_bound S hr (left E (incoming T t))
    (left_pos hE (incoming_pos T t))) _).trans_eq ?_
  have hm : Measurable (fun y ↦ readoutInverseEnergy r (left E (incoming T t) (donorDensity y))) :=
    (measurable_readoutInverseEnergy r).comp
      ((measurable_energy (left E (incoming T t))).comp measurable_donor)
  rw [mul_left_comm, ← lintegral_const_mul _ hm]
  rfl

/-- Both senders may have distinct numbers of unretained rows and
distinct purifying spaces. The recipient tests their joint input. -/
theorem two_bound (S : Sender D n J) (T : Sender D m K)
    (E : Joint D →ₗ[ℝ] ℝ) (hE : ∀ M, M.PosSemidef → 0 ≤ E M)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ t, T.weight (dataGram t) * (∫⁻ x, S.weight (dataGram x) *
      readoutInverseEnergy r (E (incoming S x ⊗ₖ incoming T t)) ∂law (Fin n × Leg D))
        ∂law (Fin m × Leg D)) ≤
    cost S r * cost T r * ∫⁻ y, ∫⁻ z, readoutInverseEnergy r (E (donorDensity y ⊗ₖ donorDensity z))
      ∂law (Leg D) ∂law (Leg D) := by
  refine (lintegral_mono (first_bound S T E hE hr)).trans ?_
  have hm : Measurable (fun t ↦ ∫⁻ y, half T E r t y ∂law (Leg D)) :=
    (measurable_half T E r).lintegral_prod_right'
  rw [lintegral_const_mul _ hm, mul_assoc]
  exact mul_le_mul_right (half_bound T E hE hr) _

theorem measurable_two (r : ℝ) :
    Measurable (fun g : Sample (Fin a × (Fin D × Fin D)) ↦
      ∫⁻ y, ∫⁻ z, readoutInverseEnergy r (probe g (donorDensity y ⊗ₖ donorDensity z))
        ∂law (Leg D) ∂law (Leg D)) := by
  have hm := (measurable_readoutInverseEnergy r).comp
    (measurable_probeTrace_joint (a := a) (A := pair (D := D)) pair_entry)
  have he (g : Sample (Fin a × (Fin D × Fin D))) :
      (∫⁻ y, ∫⁻ z, readoutInverseEnergy r (probe g (donorDensity y ⊗ₖ donorDensity z))
        ∂law (Leg D) ∂law (Leg D)) =
      ∫⁻ p, readoutInverseEnergy r (probe g (pair p)) ∂(law (Leg D)).prod (law (Leg D)) :=
    (lintegral_prod _ ((measurable_readoutInverseEnergy _).comp (pair_eval g)).aemeasurable).symm
  simp_rw [he]
  exact hm.lintegral_prod_left'

/-- At the legal 49-row recipient the two original sending blocks
cost at most their scalar factors times the certified two-gift price. -/
theorem two_senders (S : Sender 7 n J) (T : Sender 7 m K) :
    (∫⁻ g, ∫⁻ t, T.weight (dataGram t) * (∫⁻ x, S.weight (dataGram x) *
        readoutInverseEnergy (8 / 3) (gaussianProbeTrace (incoming S x ⊗ₖ incoming T t) g)
          ∂law (Fin n × Leg 7)) ∂law (Fin m × Leg 7) ∂law (Fin 49 × (Fin 7 × Fin 7))) ≤
    cost S (8 / 3) * cost T (8 / 3) *
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl 0) 2 : ℝ) := by
  refine (lintegral_mono fun g ↦ two_bound S T (probe g) (probe_pos g)
    (by norm_num : (1 : ℝ) ≤ 8 / 3)).trans ?_
  rw [lintegral_const_mul _ (measurable_two _)]
  exact mul_le_mul_right two_probe _

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

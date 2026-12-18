import PEPSProofs.CheckerboardSevenRetainedPair

/-! Native white singleton and the one- and two-edge Gaussian comparisons. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D n k : ℕ}

/-- The isotropic sender, with the paper's normalization by the
square root of the total number of independent complex coordinates. -/
def uniform (D n k : ℕ) : Sender D n (Fin n) where
  coefficients _ := (Real.sqrt k)⁻¹ • (1 : Bond n)
  weight _ := 1
  meas_coeff := measurable_const
  meas_weight := measurable_const

theorem uniform_block (x : Draw D n) :
    block ((uniform D n k).coefficients (dataGram x)) x =
      (k : ℝ)⁻¹ • (rows x * (rows x)ᴴ) := by
  simp only [uniform, block, Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_smul,
    star_trivial, Matrix.smul_mul, smul_smul, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

theorem rows_trace (e : Fin n × Leg D ≃ Fin k) (x : Draw D n) :
    (rows x * (rows x)ᴴ).trace.re = gaussianColumnEnergy (reindexSample e x) := by
  unfold gaussianColumnEnergy
  simp_rw [coordinate_reindexSample]
  rw [Equiv.sum_comp e.symm (fun i ↦ ‖coordinate i x‖ ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, rows, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem uniform_trace (e : Fin n × Leg D ≃ Fin k) (x : Draw D n) :
    (block ((uniform D n k).coefficients (dataGram x)) x).trace.re =
      gaussianColumnMean (reindexSample e x) := by
  rw [uniform_block, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    rows_trace e, gaussianColumnMean, div_eq_inv_mul]

theorem uniform_cost (e : Fin n × Leg D ≃ Fin k) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    cost (uniform D n k) r =
      ∫⁻ z, ENNReal.ofReal (gaussianColumnMean z ^ (-r)) ∂law (Fin k) := by
  have hm : Measurable (fun z : Sample (Fin k) ↦ readoutInverseEnergy r (gaussianColumnMean z)) := by
    apply (measurable_readoutInverseEnergy r).comp
    change Measurable (fun z : Sample (Fin k) ↦ gaussianColumnMean z)
    simp only [gaussianColumnMean, gaussianColumnEnergy, norm_coordinate_sq]
    fun_prop
  unfold cost
  simp_rw [uniform_trace e]
  simp only [uniform, one_mul]
  refine ((reindexSample_measurePreserving e).lintegral_comp hm).trans ?_
  apply lintegral_congr_ae
  filter_upwards [gaussianColumnEnergy_ae_pos hk] with z hz
  exact readoutInverseEnergy_of_pos hr (div_pos hz (by exact_mod_cast hk))

def whiteBlock (j : Fin 3) : CheckerboardSevenBlock := .inr (.inl j)
def rest (j : Fin 3) := 7 ^ (j.val + 1)

def white (j : Fin 3) : Sender 7 (rest j) (Fin (rest j)) :=
  uniform 7 (rest j) (whiteBlock j).rows

theorem white_size (j : Fin 3) :
    Fintype.card (Fin (rest j) × Leg 7) = (whiteBlock j).rows := by
  rw [Fintype.card_prod, Fintype.card_fin]
  change 7 ^ (j.val + 1) * 14 = 2 * 7 ^ (j.val + 2)
  rw [pow_succ _ (j.val + 1)]
  ring

def price (b : CheckerboardSevenBlock) (h : ℕ) :=
  ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ)

theorem white_price (j : Fin 3) : cost (white j) (8 / 3) ≤ price (whiteBlock j) 0 := by
  have hk : 0 < (whiteBlock j).rows := by
    change 0 < 2 * 7 ^ (j.val + 2)
    positivity
  rw [white, uniform_cost (Fintype.equivFinOfCardEq (white_size j)) hk (by norm_num)]
  exact checkerboardSeven_gaussianSingleton_noGifts_endpoint (whiteBlock j) rfl

/-- The actual two Gaussian blocks obey the product of the two
booked prices, without a donor-law hypothesis. -/
theorem white_one (i j : Fin 3) (hi : i.val ≤ 1) :
    let b : CheckerboardSevenBlock := .inl i
    (∫⁻ g, ∫⁻ x, readoutInverseEnergy (8 / 3)
        (gaussianProbeTrace (incoming (white j) x) g) ∂law (Fin (rest j) × Leg 7)
      ∂law (Fin b.rows × Fin 7)) ≤ price (whiteBlock j) 0 * price b 1 := by
  intro b
  have h := one_sender (white j) i hi
  simp only [show (white j).weight = fun _ ↦ 1 from rfl, one_mul] at h
  exact h.trans (mul_le_mul_left (white_price j) _)

/-- Two white singleton senders and a common measured 49-row
recipient, including the two scalar charges. -/
theorem white_two (j k : Fin 3) :
    (∫⁻ g, ∫⁻ t, ∫⁻ x, readoutInverseEnergy (8 / 3)
        (gaussianProbeTrace (incoming (white j) x ⊗ₖ incoming (white k) t) g)
          ∂law (Fin (rest j) × Leg 7) ∂law (Fin (rest k) × Leg 7)
        ∂law (Fin 49 × (Fin 7 × Fin 7))) ≤
    price (whiteBlock j) 0 * price (whiteBlock k) 0 * price (.inl 0) 2 := by
  have h := two_senders (white j) (white k)
  simp only [show (white j).weight = fun _ ↦ 1 from rfl,
    show (white k).weight = fun _ ↦ 1 from rfl, one_mul] at h
  exact h.trans (mul_le_mul_left (mul_le_mul' (white_price j) (white_price k)) _)

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

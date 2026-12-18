import PEPSProofs.ReadoutDeletionEightDimerPure
import PEPSProofs.CheckerboardSevenRetainedWhite

/-! Native Frobenius law for a sending dimer with one earlier white edge. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

open SevenDimerCertificate (DimerSample dimerLaw)

variable {a : ℕ}

/-- White physical row and marked edge, followed by the internal bond. -/
def columns : Fin 7 × Leg 7 ≃ Fin 14 × Fin 7 :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.prodCongr (Equiv.refl _))

def partner (x : Sample (Fin a × Fin 7)) : Matrix (Fin 7) (Fin a) ℂ :=
  fun k i ↦ star (coordinate (i, k) x)

def scale (a : ℕ) : ℝ := (Real.sqrt ((a : ℝ) * 14 * 7))⁻¹

def dimer (x : Sample (Fin a × Fin 7)) : Sender 7 7 (Fin a) where
  coefficients _ := scale a • partner x
  weight _ := 1
  meas_coeff := measurable_const
  meas_weight := measurable_const

theorem dimer_block (x : Sample (Fin a × Fin 7)) (w : Draw 7 7) :
    block ((dimer x).coefficients (dataGram w)) w =
      ((a : ℝ) * 14 * 7)⁻¹ • ((rows w * partner x) * (rows w * partner x)ᴴ) := by
  simp only [block, dimer, scale, Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, smul_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (a : ℝ) * 14 * 7)]

theorem dimer_entry (x : Sample (Fin a × Fin 7)) (w : Draw 7 7)
    (i : Fin a) (j : Leg 7) :
    (rows w * partner x) j i = ∑ k, star (coordinate (i, k) x) *
      coordinate (finProdFinEquiv j, k) (reindexSample columns w) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordinate_reindexSample, mul_comm]
  simp [rows, partner, columns]

theorem dimer_trace (x : Sample (Fin a × Fin 7)) (w : Draw 7 7) :
    (block ((dimer x).coefficients (dataGram w)) w).trace.re =
      gaussianDimerFrobenius x (reindexSample columns w) := by
  rw [dimer_block, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  change _ = (∑ i : Fin a, ∑ j : Fin 14, Complex.normSq
    (∑ k : Fin 7, star (coordinate (i, k) x) * coordinate (j, k) (reindexSample columns w))) /
      ((a : ℝ) * (14 : ℕ) * (Fintype.card (Fin 7) : ℝ))
  rw [div_eq_inv_mul, Fintype.card_fin]
  push_cast
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun j ↦ ?_
  exact congrArg Complex.normSq (dimer_entry x w i j)

theorem measurable_frobenius {b : ℕ} :
    Measurable (fun z : DimerSample a b ↦ gaussianDimerFrobenius z.1 z.2) := by
  change Measurable (fun z : DimerSample a b ↦
    (∑ i : Fin a, ∑ j : Fin b, Complex.normSq
      (∑ k : Fin 7, star (coordinate (i, k) z.1) * coordinate (j, k) z.2)) /
        ((a : ℝ) * (b : ℝ) * (Fintype.card (Fin 7) : ℝ)))
  simp only [coordinate_apply, Complex.star_def]
  fun_prop

theorem dimer_cost (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ x, cost (dimer x) r ∂law (Fin a × Fin 7)) =
    ∫⁻ z, ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-r)) ∂dimerLaw a 14 := by
  let F (z : DimerSample a 14) := readoutInverseEnergy r (gaussianDimerFrobenius z.1 z.2)
  have hm : Measurable F := (measurable_readoutInverseEnergy r).comp measurable_frobenius
  have hp := reindexSample_measurePreserving columns
  calc
    _ = ∫⁻ z, F z ∂dimerLaw a 14 := by
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      unfold cost
      simp_rw [dimer_trace]
      simp only [dimer, one_mul]
      exact hp.lintegral_comp (show Measurable (fun y ↦ F (x, y)) from
        hm.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [gaussianDimerFrobenius_ae_pos ha (by decide : 0 < 14) (by decide : 0 < 7)]
        with z hz
      exact readoutInverseEnergy_of_pos hr hz

open SevenDimerCertificate (dimerBlock all_gaussianDimer_noGifts_endpoints)

theorem dimer_price (l : Fin 3) :
    let b := dimerBlock l 0
    (∫⁻ x, cost (dimer x) (8 / 3) ∂law (Fin b.rows × Fin 7)) ≤ price b 0 := by
  intro b
  have ha : 0 < b.rows := by
    change 0 < 1 * 7 ^ (l.val + 1)
    positivity
  rw [dimer_cost ha (by norm_num)]
  exact all_gaussianDimer_noGifts_endpoints l 0

/-- A dimer with one earlier white edge sends to a measured black
singleton. In particular l = 0 covers the smallest 7 by 14 dimer.
The left side keeps both original arrays of the sending block. -/
theorem dimer_one (l i : Fin 3) (hi : i.val ≤ 1) :
    let d := dimerBlock l 0
    let b : CheckerboardSevenBlock := .inl i
    (∫⁻ x, ∫⁻ g, ∫⁻ w, readoutInverseEnergy (8 / 3)
        (gaussianProbeTrace (incoming (dimer x) w) g) ∂law (Fin 7 × Leg 7)
      ∂law (Fin b.rows × Fin 7) ∂law (Fin d.rows × Fin 7)) ≤
      price d 0 * price b 1 := by
  intro d b
  refine le_trans (b := ∫⁻ x, cost (dimer x) (8 / 3) * price b 1 ∂law (Fin d.rows × Fin 7)) ?_ ?_
  · refine lintegral_mono fun x ↦ ?_
    have h := one_sender (dimer x) i hi
    simp only [show (dimer x).weight = fun _ ↦ 1 from rfl, one_mul] at h
    exact h
  · rw [lintegral_mul_const' (price b 1) (fun x ↦ cost (dimer x) (8 / 3)) ENNReal.ofReal_ne_top]
    exact mul_le_mul_left (dimer_price l) _

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

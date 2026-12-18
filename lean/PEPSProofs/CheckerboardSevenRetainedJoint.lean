import PEPSProofs.CheckerboardSevenRetainedDimer
import PEPSProofs.CheckerboardSevenTracedOperations

/-! Three Gaussian blocks meeting at one marked edge, with both exponents and prices. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

open SevenDimerCertificate (dimerBlock)
open CheckerboardSeven (tracedTarget operationCharge operation_price)
open TracedDimer (black_single zero_rows)

variable {a b : ℕ}

def tracePrice (d : CheckerboardSevenBlock) (h : ℕ) :=
  ENNReal.ofReal (tracedTarget d h : ℝ)

def triple (a b : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ g, ∫⁻ w, readoutInverseEnergy (8 / 3)
      (gaussianProbeTrace (incoming (dimer x) w) g) ∂law (Fin 7 × Leg 7)
    ∂law (Fin b × Fin 7) ∂law (Fin a × Fin 7)

theorem traced_cost (l : Fin 3) :
    (∫⁻ x, cost (dimer x) (8 / 3) ∂law (Fin (2 * 7 ^ (l.val + 1)) × Fin 7)) ≤
    tracePrice (dimerBlock l 0) 0 := by
  have ha : 14 ≤ 2 * 7 ^ (l.val + 1) := by fin_cases l <;> decide
  have h := zero_rows ha (le_refl 14) l 0
  rw [readoutDimerDimensionMoment_eq_frobenius (by omega) (by decide) (by decide)
    (by norm_num)] at h
  rw [dimer_cost (by omega) (by norm_num)]
  exact h

theorem traced_probe (i : Fin 3) (hi : i.val ≤ 1) :
    (∫⁻ g, ∫⁻ y, readoutInverseEnergy (8 / 3) (probe g (donorDensity y)) ∂law (Leg 7)
      ∂law (Fin (2 * 7 ^ (i.val + 2)) × Fin 7)) ≤
      tracePrice (.inl i) 1 := by
  refine (inverse_probe_eq (A := donorDensity) (fun _ _ ↦ measurable_donor.eval_matrix)
    donor_pos (donor_trace (by decide : 0 < 7)) (by norm_num : (0 : ℝ) ≤ 8 / 3)
    (by positivity : 0 < 2 * 7 ^ (i.val + 2))).trans_le ?_
  exact black_single i (h := 1) (by
    change 1 ≤ 1 * (4 - (i.val + 2) - 0)
    omega)

theorem traced_conditional (x : Sample (Fin a × Fin 7)) (i : Fin 3) (hi : i.val ≤ 1) :
    (∫⁻ g, ∫⁻ w, readoutInverseEnergy (8 / 3)
        (gaussianProbeTrace (incoming (dimer x) w) g) ∂law (Fin 7 × Leg 7)
      ∂law (Fin (2 * 7 ^ (i.val + 2)) × Fin 7)) ≤
      cost (dimer x) (8 / 3) * tracePrice (.inl i) 1 := by
  have h (g : Sample (Fin (2 * 7 ^ (i.val + 2)) × Fin 7)) :=
    sender_bound (dimer x) (by norm_num : (1 : ℝ) ≤ 8 / 3) (probe g) (probe_pos g)
  simp only [show (dimer x).weight = fun _ ↦ 1 from rfl, one_mul] at h
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ (measurable_one _)]
  exact mul_le_mul_right (traced_probe i hi) _

theorem traced_triple (l i : Fin 3) (hi : i.val ≤ 1) :
    triple (2 * 7 ^ (l.val + 1)) (2 * 7 ^ (i.val + 2)) ≤
      tracePrice (dimerBlock l 0) 0 * tracePrice (.inl i) 1 := by
  unfold triple
  refine (lintegral_mono fun x ↦ traced_conditional x i hi).trans ?_
  rw [lintegral_mul_const' (tracePrice (.inl i) 1) (fun x ↦ cost (dimer x) (8 / 3))
    ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (traced_cost l) _

theorem paired_charge (d b : CheckerboardSevenBlock) (hb : 1 ≤ b.capacity)
    {u v : ℝ≥0∞} (hu : u ≤ price d 0 * price b 1)
    (hv : v ≤ tracePrice d 0 * tracePrice b 1) :
    u ^ (3 / 8 : ℝ) * v ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp ((operationCharge d 0 : ℝ) + operationCharge b 1)) := by
  have hr : (0 : ℝ) ≤ 3 / 8 := by norm_num
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hu hr) (ENNReal.rpow_le_rpow hv hr)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.mul_rpow_of_nonneg _ _ hr, mul_mul_mul_comm,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' (operation_price d (Nat.zero_le _)) (operation_price b hb)

/-- The three-vertex Gaussian estimate with no independent-donor
assumption. The black rows double on both ends in the traced copy. -/
theorem joint_triple (l i : Fin 3) (hi : i.val ≤ 1) :
    triple (7 ^ (l.val + 1)) (7 ^ (i.val + 2)) ^ (3 / 8 : ℝ) *
      triple (2 * 7 ^ (l.val + 1)) (2 * 7 ^ (i.val + 2)) ^ (3 / 8 : ℝ) ≤
    ENNReal.ofReal (Real.exp ((operationCharge (dimerBlock l 0) 0 : ℝ) +
      operationCharge (.inl i) 1)) := by
  refine paired_charge _ _ ?_ ?_ (traced_triple l i hi)
  · change 1 ≤ 1 * (4 - (i.val + 2) - 0)
    omega
  · have h := dimer_one l i hi
    have hr : (dimerBlock l 0).rows = 7 ^ (l.val + 1) := one_mul _
    have hb : CheckerboardSevenBlock.rows (.inl i) = 7 ^ (i.val + 2) := one_mul _
    dsimp only at h
    rw [hr, hb] at h
    exact h

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

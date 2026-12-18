import PEPSProofs.CheckerboardWardProbes
import PEPSProofs.CheckerboardSignedRayTransport

/-! Probe coordinates on the measured slice in fd:eq:checker6hardblack.
Both physical blocks share one rotation and only the chosen one carries
a numerator. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {p : ℕ}

def cbWardLift (s : Fin p) (C : CbWardProbe I) : CbWardProbe (I × Fin p) :=
  fun q ↦ if q.1.2.2 = s ∧ q.2.2.2 = s then C ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1)) else 0

theorem cbWard_lift_sum {A : Type*} [AddCommMonoid A] (s : Fin p) (C : CbWardProbe I)
    (F : ((Fin 6 × (I × Fin p)) × (Fin 6 × (I × Fin p))) → ℂ → A)
    (hF : ∀ q, F q 0 = 0) :
    let e : Fin 6 × I → Fin 6 × (I × Fin p) := fun q ↦ (q.1, q.2, s)
    (∑ q, F q (cbWardLift s C q)) = ∑ q, F (e q.1, e q.2) (C q) := by
  intro e
  have he : Function.Injective e :=
    (show Function.LeftInverse (fun q ↦ (q.1, q.2.1)) e from fun _ ↦ rfl).injective
  symm
  refine Fintype.sum_of_injective (Prod.map e e) (he.prodMap he) _ _ ?_ ?_
  · rintro ⟨⟨r, i, u⟩, t, j, v⟩ h
    have hn : ¬(u = s ∧ v = s) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨((r, i), (t, j)), rfl⟩
    simp only [cbWardLift, ite_eq_right hn, hF]
  · intro q
    simp [cbWardLift, e, Prod.map]

theorem cbWard_lift_size (s : Fin p) (C : CbWardProbe I) :
    cbWardSize (cbWardLift s C) = cbWardSize C := by
  exact cbWard_lift_sum s C (fun _ z ↦ Complex.normSq z) (fun _ ↦ map_zero _)

theorem cbWard_lift_signal (s : Fin p) (C : CbWardProbe I) (g : Sample (Fin 6 × (I × Fin p))) :
    deletionRawQuadratic (cbWardLift s C) g = deletionRawQuadratic C (checkerboardSignedSpectralBlock s g) := by
  have h (q : Fin 6 × I) : coordinate q (checkerboardSignedSpectralBlock s g) =
      coordinate (q.1, q.2, s) g := by
    rw [checkerboardSignedSpectralBlock, coordinate_closedRowBlock, coordinate_reindexSample]
    rfl
  unfold deletionRawQuadratic
  simp_rw [h]
  exact cbWard_lift_sum s C (fun q z ↦ z * (coordinate q.1 g * conj (coordinate q.2 g)))
    (fun _ ↦ zero_mul _)

theorem cbWard_lift_admissible (s : Fin p) (C : CbWardProbe I) (keep : Bool)
    (hc : cbWardAdmissible keep C) : cbWardAdmissible keep (cbWardLift s C) := by
  cases keep
  · have h := cbWard_probe_trace false C hc
    change (∑ q, cbWardLift s C (q, q)) = 0
    simpa [cbWardLift, Fintype.sum_prod_type] using h
  · change ∀ i, ∑ r, C ((r, i), (r, i)) = 0 at hc
    change ∀ q, ∑ r, cbWardLift s C ((r, q), (r, q)) = 0
    rintro ⟨i, u⟩
    by_cases h : u = s <;> simp [cbWardLift, h, hc]

def cbWardRowPair (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Matrix I I ℂ) : CbWardProbe I :=
  deletionRowCoefficient (fun r : Fin 6 × Fin 6 ↦ H r.2 r.1) (fun ij : I × I ↦ B ij.1 ij.2)

theorem cbWard_row_size (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Matrix I I ℂ) :
    cbWardSize (cbWardRowPair H B) = ‖H‖ ^ 2 * ‖B‖ ^ 2 / 36 := by
  have hh : (∑ a : Fin 6 × Fin 6, Complex.normSq (H a.2 a.1)) = ‖H‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    simp only [Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
  have hb : (∑ a : I × I, Complex.normSq (B a.1 a.2)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
  rw [← hh, ← hb]
  calc
    _ = ∑ a : (Fin 6 × Fin 6) × (I × I),
        Complex.normSq (H a.1.2 a.1.1) * Complex.normSq (B a.2.1 a.2.2) / 36 := by
      refine Fintype.sum_equiv (Equiv.prodProdProdComm (Fin 6) I (Fin 6) I) _ _ fun a ↦ ?_
      norm_num [cbWardRowPair, deletionRowCoefficient, Complex.normSq_mul, Complex.normSq_div,
        Equiv.prodProdProdComm]
    _ = _ := by rw [← Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem cbWard_row_admissible (keep : Bool) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (B : Matrix I I ℂ) (ht : if keep then H.trace = 0 else B.trace = 0) :
    cbWardAdmissible keep (cbWardRowPair H B) := by
  cases keep
  · change B.trace = 0 at ht
    change (∑ q, cbWardRowPair H B (q, q)) = 0
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [cbWardRowPair, deletionRowCoefficient, ← Finset.sum_div, ← Finset.mul_sum]
    change H i i * B.trace / _ = 0
    rw [ht, mul_zero, zero_div]
  · change H.trace = 0 at ht
    change ∀ i, ∑ r, cbWardRowPair H B ((r, i), (r, i)) = 0
    intro i
    simp only [cbWardRowPair, deletionRowCoefficient, ← Finset.sum_div, ← Finset.sum_mul]
    change H.trace * B i i / _ = 0
    rw [ht, zero_mul, zero_div]

variable [DecidableEq I]

def cbWardConjugate (U : unitaryGroup I ℂ) (B : Matrix I I ℂ) := (U.valᴴ * Bᵀ * U.val)ᵀ

theorem cbWard_conjugate_norm (U : unitaryGroup I ℂ) (B : Matrix I I ℂ) :
    ‖cbWardConjugate U B‖ ^ 2 = ‖B‖ ^ 2 := by
  have h := deletion_unitary_conj_frobenius_sq U Bᵀ
  simpa only [Fintype.sum_prod_type, cbWardConjugate, Matrix.frobenius_norm_sq_eq_sum,
    Matrix.transpose_apply, Complex.normSq_eq_norm_sq] using h

theorem cbWard_conjugate_trace (U : unitaryGroup I ℂ) (B : Matrix I I ℂ) :
    (cbWardConjugate U B).trace = B.trace := by
  rw [cbWardConjugate, trace_transpose, trace_mul_cycle,
    show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self _, Matrix.one_mul, trace_transpose]

def cbWardSliceProbe (s : Fin p) (U : Fin p → unitaryGroup I ℂ) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (B : Matrix I I ℂ) :=
  cbWardLift s (cbWardRowPair H (cbWardConjugate (U s) B))

theorem cbWard_slice_probe (s : Fin p) (U : Fin p → unitaryGroup I ℂ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Matrix I I ℂ) (g : Sample (Fin p × (Fin 6 × I))) :
    deletionRawQuadratic (cbWardSliceProbe s U H B) (checkerboardRootRotation 6 U g) =
      (deletionRowOutput B (closedRowBlock s g) * H).trace := by
  rw [cbWardSliceProbe, cbWard_lift_signal, cbWardRowPair, deletionRowOutput_pairing]
  have h : checkerboardSignedSpectralBlock s (checkerboardRootRotation 6 U g) =
      gaussianRotateRows 6 (U s) (closedRowBlock s g) :=
    checkerboardSignedSpectralBlock_rotate U s g
  rw [h, cbWardConjugate, checkerboardSignedRowOutput_rotate]

theorem cbWard_slice_size (s : Fin p) (U : Fin p → unitaryGroup I ℂ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Matrix I I ℂ) {b : ℝ} (hb : 0 ≤ b) :
    cbWardSize (cbWardSliceProbe s U (Real.sqrt b • H) B) = b * (‖H‖ ^ 2 * ‖B‖ ^ 2 / 36) := by
  rw [cbWardSliceProbe, cbWard_lift_size, cbWard_row_size, cbWard_conjugate_norm,
    norm_smul_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb]
  ring

theorem cbWard_slice_admissible (s : Fin p) (U : Fin p → unitaryGroup I ℂ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Matrix I I ℂ) (b : ℝ) (keep : Bool)
    (ht : if keep then H.trace = 0 else B.trace = 0) :
    cbWardAdmissible keep (cbWardSliceProbe s U (Real.sqrt b • H) B) := by
  apply cbWard_lift_admissible
  apply cbWard_row_admissible
  cases keep <;> simp at ht <;> simp [cbWard_conjugate_trace, ht, Matrix.trace_smul]

end PEPSProofs.ReadoutBorn

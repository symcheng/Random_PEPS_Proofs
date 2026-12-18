import PEPSProofs.CheckerboardSevenRetainedDimer

/-! Dimer arrays with all white outgoing row counts and an arbitrary black partner. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {a b m n : ℕ} {R I : Type*} [Fintype R] [Fintype I]

/-- Keep only the physical index and one white bond. The remaining m white
indices are columns of the fresh white draw and pass unchanged to the output. -/
def wideMap (e : Fin 7 × Fin m ≃ Fin n) (M : Matrix (Fin 7) R ℂ) :
    Matrix (Fin n) (R × Fin m) ℂ :=
  ((M ⊗ₖ (1 : Bond m)).submatrix e.symm id)

def wide (e : Fin 7 × Fin m ≃ Fin n) (a b : ℕ) (M : Matrix (Fin 7) R ℂ) :
    Sender 7 n (R × Fin m) where
  coefficients _ := (Real.sqrt ((a : ℝ) * b * 7))⁻¹ • wideMap e M
  weight _ := 1
  meas_coeff := measurable_const
  meas_weight := measurable_const

def whiteOrder (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b) :
    Fin n × Leg 7 ≃ Fin b × Fin 7 := by
  let f : (Fin 7 × Fin m) × Leg 7 ≃ (Leg 7 × Fin m) × Fin 7 :=
    { toFun := fun t ↦ ((t.2, t.1.2), t.1.1)
      invFun := fun t ↦ ((t.2,t.1.2),t.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.symm.prodCongr (Equiv.refl _)).trans (f.trans (h.prodCongr (Equiv.refl _)))

theorem white_entry (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (x : Draw 7 n) (d : Fin 7) (j : Leg 7) (l : Fin m) :
    coordinate (h (j,l),d) (reindexSample (whiteOrder e h) x) =
      rows x j (e (d,l)) := by
  rw [coordinate_reindexSample]
  change coordinate (e (d, (h.symm (h (j,l))).2), (h.symm (h (j,l))).1) x = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype R] in
theorem wide_entry (e : Fin 7 × Fin m ≃ Fin n) (M : Matrix (Fin 7) R ℂ)
    (x : Draw 7 n) (i : R) (j : Leg 7) (l : Fin m) :
    (rows x * wideMap e M) j (i,l) =
      ∑ d : Fin 7, M d i * rows x j (e (d,l)) := by
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [wideMap, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

theorem wide_block (e : Fin 7 × Fin m ≃ Fin n) (M : Matrix (Fin 7) R ℂ)
    (x : Draw 7 n) (a b : ℕ) :
    block ((wide e a b M).coefficients (dataGram x)) x =
      ((a : ℝ) * b * 7)⁻¹ • ((rows x * wideMap e M) * (rows x * wideMap e M)ᴴ) := by
  simp only [block, wide, Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, smul_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity :
      0 ≤ (a : ℝ) * b * 7)]

/-- A single Frobenius sum covers all output sizes and all purification ranks. -/
def paired (a : ℕ) (M : Matrix (Fin 7) R ℂ) (z : Sample (Fin b × Fin 7)) : ℝ :=
  (∑ i, ∑ j : Fin b, Complex.normSq (∑ d, M d i * coordinate (j,d) z)) /
    ((a : ℝ) * b * 7)

theorem wide_trace (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (M : Matrix (Fin 7) R ℂ) (x : Draw 7 n) (a : ℕ) :
    (block ((wide e a b M).coefficients (dataGram x)) x).trace.re =
      paired a M (reindexSample (whiteOrder e h) x) := by
  rw [wide_block, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, paired,
    div_eq_inv_mul]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← h.sum_comp]
  simp only [Fintype.sum_prod_type, wide_entry, white_entry, Complex.sq_norm]

theorem measurable_pair {X : Type*} [MeasurableSpace X] {M : X → Matrix (Fin 7) R ℂ}
    (hm : Measurable M) {y : X → Sample (Fin b × Fin 7)} (hy : Measurable y) (a : ℕ) :
    Measurable (fun t ↦ paired a (M t) (y t)) := by
  unfold paired
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  apply Complex.continuous_normSq.measurable.comp
  refine Finset.measurable_fun_sum _ fun d _ ↦ hm.eval_matrix.mul ?_
  simp only [coordinate_apply]
  fun_prop

theorem wide_cost (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (M : Matrix (Fin 7) R ℂ) (a : ℕ) (r : ℝ) :
    cost (wide e a b M) r =
      ∫⁻ z, readoutInverseEnergy r (paired a M z) ∂law (Fin b × Fin 7) := by
  unfold cost
  simp_rw [wide_trace e h M]
  simp only [wide, one_mul]
  exact (reindexSample_measurePreserving (whiteOrder e h)).lintegral_comp
    ((measurable_readoutInverseEnergy r).comp
      (measurable_pair (measurable_const (a := M)) measurable_id a))

theorem measurable_wide_cost {X : Type*} [MeasurableSpace X] {M : X → Matrix (Fin 7) R ℂ}
    (hm : Measurable M) (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (a : ℕ) (r : ℝ) : Measurable (fun t ↦ cost (wide e a b (M t)) r) := by
  simp_rw [wide_cost e h]
  have hf : Measurable (fun t : X × Sample (Fin b × Fin 7) ↦
      readoutInverseEnergy r (paired a (M t.1) t.2)) :=
    (measurable_readoutInverseEnergy r).comp
      (measurable_pair (hm.comp measurable_fst) measurable_snd a)
  exact hf.lintegral_prod_right'

end PEPSProofs.ReadoutBorn.SevenBoundary

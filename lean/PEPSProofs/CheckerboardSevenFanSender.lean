import PEPSProofs.CheckerboardSevenFanTransfer
import PEPSProofs.CheckerboardSevenRetainedSender

/-! Reindex an existing Gaussian sender, charging the full block before cutting any leg. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → O → B × Fin D → ℂ}
  {P : Type*} [Fintype P] {n : ℕ}

/-- The column basis separates outgoing labels from old purification indices. -/
def packed (e : B × J ≃ P) (M : Matrix (Leg D) P ℂ) : Bundle B J D :=
  WithLp.toLp 2 fun t ↦ M t.2.2 (e (t.1,t.2.1))

theorem packed_radius (e : B × J ≃ P) (M : Matrix (Leg D) P ℂ) :
    ‖packed e M‖ ^ 2 = (M * Mᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.trace_mul_comm,
    Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
    ← e.sum_comp (fun p ↦ ∑ i, ‖M i p‖ ^ 2)]
  simp only [Fintype.sum_prod_type, packed, PiLp.toLp_apply]

omit [Fintype B] [Fintype J] [Fintype P] in
theorem spin_packed (e : B × J ≃ P) (U : Rotation D) (M : Matrix (Leg D) P ℂ)
    (b : B) (d : Fin D) (p : Fin 2) (j : J) :
    spin U (packed e M) ((b,d),p,j) = (U.valᴴ * M) (p,d) (e (b,j)) := by
  rfl

omit [Fintype B] [Fintype J] [Fintype P] in
theorem spin_packed_one (e : B × J ≃ P) (M : Matrix (Leg D) P ℂ)
    (b : B) (d : Fin D) (p : Fin 2) (j : J) :
    spin 1 (packed e M) ((b,d),p,j) = M (p,d) (e (b,j)) := by
  rw [spin_packed]
  simp

def sending (S : Sender D n P) (e : B × J ≃ P) (x : Draw D n) : Bundle B J D :=
  packed e (rows x * S.coefficients (dataGram x))

omit [Fintype B] [Fintype J] [Fintype P] in
theorem sending_rotate (S : Sender D n P) (e : B × J ≃ P) (U : Rotation D) (x : Draw D n) :
    spin 1 (sending S e (gaussianRotateRows n U x)) = spin U (sending S e x) := by
  ext ⟨⟨b,d⟩,p,j⟩
  rw [sending, sending, spin_packed_one, spin_packed, dataGram_rotate, rows_rotate, Matrix.mul_assoc]

omit [Fintype P] in
theorem measurable_sending (S : Sender D n P) (e : B × J ≃ P) :
    Measurable (sending S e) := by
  unfold sending packed
  apply (PiLp.continuous_toLp 2 (fun _ : B × J × Leg D ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    continuous_rows.measurable.eval_matrix.mul
      (S.meas_coeff.comp continuous_dataGram.measurable).eval_matrix

theorem sending_norm (S : Sender D n P) (e : B × J ≃ P) (x : Draw D n) :
    ‖sending S e x‖ ^ 2 = (block (S.coefficients (dataGram x)) x).trace.re := by
  exact packed_radius e _

theorem sending_cost (S : Sender D n P) (e : B × J ≃ P) (r : ℝ) :
    (∫⁻ x, S.weight (dataGram x) * readoutInverseEnergy r (‖sending S e x‖ ^ 2)
      ∂law (Fin n × Leg D)) = cost S r := by
  simp_rw [sending_norm]
  rfl

theorem draw_preserving (n : ℕ) (U : Rotation D) :
    MeasurePreserving (fun x : Draw D n ↦ gaussianRotateRows n U x)
      (law (Fin n × Leg D)) (law (Fin n × Leg D)) := by
  exact gaussianRotateRows_measurePreserving n U

/-- The kernel is integrated against the actual sender law before the comparison.
Its only analytic hypotheses are the one-edge splits and the terminal integral. -/
theorem sender_split [Fintype I] {L : Type*} [Fintype L]
    (S : Sender D n P) (e : B × J ≃ P)
    (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (lab : L → B → I) (hinj : ∀ b b', (∀ l, lab l b = lab l b') → b = b')
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞} (hk : K ≠ 0)
    (hs : ∀ l (v : Input (B × Fin D) (Fin 2 × J)), ‖v‖ = 1 → moment μ A r v ≤
      ∑ i, ENNReal.ofReal (weight (fun t ↦ lab l t.1) v i) *
        moment μ A r (slice (fun t ↦ lab l t.1) v i))
    (hK : ∀ b, delivered μ A r b ≤ K) :
    (∫⁻ x, S.weight (dataGram x) * moment μ A r (spin 1 (sending S e x))
      ∂law (Fin n × Leg D)) ≤ cost S r * K := by
  rw [← sending_cost S e]
  refine weighted_transfer (μ := μ) (ν := law (Fin n × Leg D)) (ψ := sending S e) (w := fun x ↦ S.weight (dataGram x))
    hA (S.meas_weight.comp continuous_dataGram.measurable)
    (measurable_sending S e) (fun U x ↦ gaussianRotateRows n U x) (draw_preserving n)
    (fun U x ↦ sending_rotate S e U x) ?_ hr hk ?_
  · intro U x
    exact congrArg S.weight (dataGram_rotate U x)
  exact rotor_bound hA lab hinj hr hs hK

end PEPSProofs.ReadoutBorn.SevenBoundary

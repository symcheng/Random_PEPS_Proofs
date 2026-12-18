import PEPSProofs.LowCornerPuritySite
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Product Haar averaging for the low-corner comparison. Inserting
a fresh rotation in one coordinate preserves product Haar measure.
It is therefore legitimate to keep the original signal in both
branches of the induction. -/

open Matrix MeasureTheory Finset TopologicalSpace
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.LowCorner

variable {D p : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

abbrev Rotations (L : Type*) (D p : ℕ) := L → Rotation D p

def rotationLaw (L : Type*) [Fintype L] (D p : ℕ) : Measure (Rotations L D p) :=
  Measure.pi (fun _ : L ↦ unitaryHaar (Leg D p))

instance : IsProbabilityMeasure (rotationLaw L D p) := by
  unfold rotationLaw
  infer_instance

theorem rotation_metrizable (D p : ℕ) : MetrizableSpace (Rotation D p) := by
  let _ : MetrizableSpace (Operator (Leg D p)) :=
    inferInstanceAs (MetrizableSpace (Leg D p → Leg D p → ℂ))
  exact MetrizableSpace.subtype (unitaryGroup (Leg D p) ℂ : Set (Operator (Leg D p)))

attribute [local instance] rotation_metrizable

omit [DecidableEq L] in
theorem continuous_integrable {f : Rotations L D p → ℝ} (hf : Continuous f) :
    Integrable f (rotationLaw L D p) := by
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem spin_hermitian (W : Rotations L D p) {X : FreshJoint L D p}
    (hx : X.IsHermitian) : (spin W X).IsHermitian := by
  exact Matrix.isHermitian_conjTranspose_mul_mul _ hx

theorem spin_density (W : Rotations L D p) (A : FreshJoint L D p)
    (ha : A.PosSemidef) (ht : A.trace = 1) :
    (spin W A).PosSemidef ∧ (spin W A).trace = 1 := by
  refine ⟨ha.conjTranspose_mul_mul_same _, ?_⟩
  dsimp only [spin]
  rw [Matrix.trace_mul_cycle, Matrix.rectKronecker_conjTranspose, Matrix.rectKronecker_mul]
  simp only [show ∀ l, (W l).val * (W l).valᴴ = 1 from fun l ↦ (W l).property.2,
    Matrix.rectKronecker_one, Matrix.one_mul, ht]

theorem spin_mul (W V : Rotations L D p) (X : FreshJoint L D p) :
    spin (W * V) X = spin V (spin W X) := by
  dsimp only [spin, Pi.mul_apply, Submonoid.coe_mul]
  rw [← Matrix.rectKronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem spin_continuous (X : FreshJoint L D p) :
    Continuous (fun W : Rotations L D p ↦ spin W X) := by
  have hk : Continuous fun W : Rotations L D p ↦ rectKronecker (fun i ↦ (W i).val) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.rectKronecker_apply]
    exact continuous_finsetProd _ fun l _ ↦
      (TensorPower.continuous_unitary_apply _ _ _).comp (continuous_apply l)
  exact (hk.star.matrix_mul continuous_const).matrix_mul hk

theorem energy_continuous (m : L → Mode) (X : FreshJoint L D p) :
    Continuous (fun W : Rotations L D p ↦ frameEnergy m (spin W X)) := by
  exact continuous_finsetSum _ fun _ _ ↦
    ((spin_continuous X).matrix_mul continuous_const).matrix_trace.norm.pow _

omit [Fintype L] in
theorem turn_continuous (l : L) :
    Continuous (turn (D := D) (p := p) l) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = l
  · simp only [turn, ite_eq_left hi]
    exact continuous_id
  · simp only [turn, ite_eq_right hi]
    exact continuous_const

private theorem rotation_right (D p : ℕ) :
    Measure.IsMulRightInvariant (unitaryHaar (Leg D p)) := by
  constructor
  intro g
  let μ := unitaryHaar (Leg D p)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μ.map (· * g)) μ

theorem fresh_average (l : L) {f : Rotations L D p → ℝ} (hf : Continuous f) :
    let g := fun W ↦ ∫ U, f (W * turn l U) ∂unitaryHaar (Leg D p)
    Integrable g (rotationLaw L D p) ∧ (∫ W, g W ∂rotationLaw L D p) = ∫ W, f W ∂rotationLaw L D p := by
  let μ := rotationLaw L D p
  let ν := unitaryHaar (Leg D p)
  have hν := rotation_right D p
  have hr : Measure.IsMulRightInvariant μ := by
    unfold μ rotationLaw
    infer_instance
  have hc : Continuous fun w : Rotations L D p × Rotation D p ↦ f (w.1 * turn l w.2) :=
    hf.comp (continuous_fst.mul ((turn_continuous l).comp continuous_snd))
  have hi : Integrable (Function.uncurry (fun W U ↦ f (W * turn l U))) (μ.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi.integral_prod_left, ?_⟩
  dsimp only
  rw [integral_integral_swap hi]
  have he (U : Rotation D p) : (∫ W, f (W * turn l U) ∂μ) = ∫ W, f W ∂μ :=
    integral_mul_right_eq_self f _
  simp only [he, integral_const, probReal_univ, one_smul]
  rfl

def jointWeight (J : Finset L) (A X : FreshJoint L D p) (m : L → Mode)
    (W : Rotations L D p) : ℝ :=
  frameEnergy m (spin W A) * frameEnergy (mask J .selected) (spin W X)

def jointMean (J : Finset L) (A X : FreshJoint L D p) (m : L → Mode) : ℝ :=
  ∫ W, jointWeight J A X m W ∂rotationLaw L D p

theorem joint_continuous (J : Finset L) (A X : FreshJoint L D p) (m : L → Mode) :
    Continuous (jointWeight J A X m) := by
  exact (energy_continuous m A).mul (energy_continuous _ X)

theorem joint_step (h : Pair D p) (J : Finset L) (A X : FreshJoint L D p)
    (ha : A.IsHermitian) (hx : X.IsHermitian) (m : L → Mode) (l : L) (hm : m l = .live) :
    let b := decide (l ∈ J)
    jointMean J A X m ≤ marginal D p b * jointMean J A X (Function.update m l .traced) +
      whole D p b * jointMean J A X (Function.update m l .retained) := by
  intro b
  let μ := rotationLaw L D p
  let ν := unitaryHaar (Leg D p)
  let g := fun r (W : Rotations L D p) ↦ ∫ U, jointWeight J A X r (W * turn l U) ∂ν
  have he (r) : Integrable (g r) μ ∧ (∫ W, g r W ∂μ) = jointMean J A X r :=
    fresh_average l (joint_continuous J A X r)
  let t := Function.update m l .traced
  let a := Function.update m l .retained
  rw [← (he m).2, ← (he t).2, ← (he a).2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((he t).1.const_mul _) ((he a).1.const_mul _)]
  refine integral_mono (he m).1 (((he t).1.const_mul _).add ((he a).1.const_mul _)) fun W ↦ ?_
  simp only [g, jointWeight, spin_mul]
  exact turn_comparison h l m hm J _ _ (spin_hermitian W ha) (spin_hermitian W hx)

theorem joint_terminal (h : Pair D p) (J : Finset L) (A X : FreshJoint L D p)
    (ha : A.PosSemidef) (ht : A.trace = 1) (R : Finset L) :
    jointMean J A X (mask R .retained) ≤
      ∫ W, frameEnergy (mask J .selected) (spin W X) ∂rotationLaw L D p := by
  refine integral_mono (continuous_integrable (joint_continuous _ _ _ _))
    (continuous_integrable (energy_continuous _ _)) fun W ↦ ?_
  have hd := spin_density W A ha ht
  exact mul_le_of_le_one_left (frameEnergy_nonneg _ _) (retained_le h R _ hd.1 hd.2)

theorem joint_iteration (h : Pair D p) (J : Finset L) (A X : FreshJoint L D p)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hx : X.IsHermitian)
    (S : Finset L) (m : L → Mode)
    (hm : ∀ i, (m i = .live ↔ i ∈ S) ∧ m i ≠ .selected) :
    jointMean J A X m ≤
      (∏ l ∈ S, (alpha D (decide (l ∈ J)) : ℝ)) *
        (∫ W, frameEnergy (mask J .selected) (spin W X) ∂rotationLaw L D p) := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    let R := univ.filter (fun i ↦ m i = .retained)
    have he : m = mask R .retained := by
      funext i
      have hi := hm i
      cases hi' : m i <;> simp [mask, R, hi'] at hi ⊢
    rw [he, prod_empty, one_mul]
    exact joint_terminal h J A X ha ht R
  | @insert l S hl ih =>
    have hstep (b : Mode) (hb : b ≠ .live) (hb' : b ≠ .selected) :
        ∀ i, (Function.update m l b i = .live ↔ i ∈ S) ∧ Function.update m l b i ≠ .selected := by
      intro i
      by_cases he : i = l
      · subst i
        simp [hl, hb, hb']
      · simpa only [Function.update_of_ne he, mem_insert, he, false_or] using hm i
    have ht' := ih _ (hstep .traced (by decide) (by decide))
    have ha' := ih _ (hstep .retained (by decide) (by decide))
    have hc := price_split h (decide (l ∈ J))
    refine (joint_step h J A X ha.isHermitian hx m l ((hm l).1.mpr (mem_insert_self _ _))).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ht' hc.1)
      (mul_le_mul_of_nonneg_left ha' hc.2.1)).trans_eq ?_
    rw [← add_mul, hc.2.2, prod_insert hl, mul_assoc]

def gain (D i j : ℕ) : ℝ := (alpha D false : ℝ) ^ (i - j) * (alpha D true : ℝ) ^ j

theorem gain_eq (D : ℕ) (J : Finset L) :
    (∏ l : L, (alpha D (decide (l ∈ J)) : ℝ)) = gain D (Fintype.card L) J.card := by
  rw [← prod_mul_prod_compl J, mul_comm]
  have h₀ : (∏ l ∈ Jᶜ, (alpha D (decide (l ∈ J)) : ℝ)) =
      (alpha D false : ℝ) ^ (Fintype.card L - J.card) := by
    rw [← Finset.card_compl, ← Finset.prod_const]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [decide_eq_false (mem_compl.mp hi)]
  have h₁ : (∏ l ∈ J, (alpha D (decide (l ∈ J)) : ℝ)) = (alpha D true : ℝ) ^ J.card := by
    rw [← Finset.prod_const]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [decide_eq_true hi]
  rw [h₀, h₁, gain]

/-- Purity comparison on any finite number of independent neighbours.
The signal need not have been centred in advance. -/
theorem rotation_bound (h : Pair D p) (J : Finset L) (A X : FreshJoint L D p)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hx : X.IsHermitian) :
    let μ := rotationLaw L D p
    let F := fun W ↦ frameEnergy (mask J .selected) (spin W X)
    (∫ W, ‖reduced (spin W A)‖ ^ 2 * F W ∂μ) ≤
      gain D (Fintype.card L) J.card * ∫ W, F W ∂μ := by
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  have hb := joint_iteration h J A X ha ht hx univ (fun _ ↦ .live) (by simp)
  simp only [jointMean, jointWeight, live_energy, gain_eq] at hb
  exact hb

variable {T : Type*} [Fintype T]

def rotatedError (J : Finset L) (X : T → FreshJoint L D p) (W : Rotations L D p) : ℝ :=
  ∑ t, frameEnergy (mask J .selected) (spin W (X t))

theorem rotatedError_continuous (J : Finset L) (X : T → FreshJoint L D p) :
    Continuous (rotatedError J X) := by
  exact continuous_finsetSum _ fun t _ ↦ energy_continuous _ _

theorem rotatedPurity_continuous (h : Pair D p) (A : FreshJoint L D p) :
    Continuous (fun W ↦ ‖reduced (spin W A)‖ ^ 2) := by
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  simpa only [live_energy] using energy_continuous (fun _ ↦ .live) A

theorem rotation_sum (h : Pair D p) (J : Finset L) (A : FreshJoint L D p) (X : T → FreshJoint L D p)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hx : ∀ t, (X t).IsHermitian) :
    (∫ W, ‖reduced (spin W A)‖ ^ 2 * rotatedError J X W ∂rotationLaw L D p) ≤
      gain D (Fintype.card L) J.card * ∫ W, rotatedError J X W ∂rotationLaw L D p := by
  let f t := fun W ↦ frameEnergy (mask J .selected) (spin W (X t))
  have hc (t) : Continuous (f t) := energy_continuous _ _
  unfold rotatedError
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun t _ ↦ ?_), integral_finsetSum _ (fun t _ ↦ ?_), mul_sum]
  · exact sum_le_sum fun t _ ↦ rotation_bound h J A (X t) ha ht (hx t)
  · exact continuous_integrable (hc _)
  · exact continuous_integrable ((rotatedPurity_continuous h A).mul (hc _))

end PEPSProofs.LowCorner

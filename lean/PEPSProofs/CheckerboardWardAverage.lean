import PEPSProofs.CheckerboardWardObservable
import QICLean.Algebra.FiniteKroneckerProduct
import Mathlib.MeasureTheory.Integral.Pi

/-! Independent local rotations in fd:eq:checker6purity. Each white
site uses the same unitary on every copy, and different sites use
independent unitaries. -/

open Matrix TensorPower MeasureTheory Finset
open scoped Matrix
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L D : Type*} {k : ℕ}

def cbWardAxes (L D : Type*) (k : ℕ) : (Fin k → L → D) ≃ (L → Fin k → D) :=
  ⟨Function.swap, Function.swap, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable [Fintype L]

def cbWardSiteOp (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) :=
  (rectKronecker R).submatrix (cbWardAxes L D k) (cbWardAxes L D k)

theorem cbWard_site_apply (R : L → Matrix (Fin k → D) (Fin k → D) ℂ)
    (x y : Fin k → L → D) :
    cbWardSiteOp R x y = ∏ l, R l (fun v ↦ x v l) (fun v ↦ y v l) := by
  rfl

theorem cbWard_site_observable [DecidableEq L] (J : Finset L)
    (C B : Matrix (Fin k → D) (Fin k → D) ℂ) :
    cbWardSiteOp (fun l ↦ if l ∈ J then C else B) = cbWardObservable J C B := by
  ext x y
  rw [cbWard_site_apply, ← Finset.prod_mul_prod_compl J, mul_comm]
  unfold cbWardObservable
  rw [← Finset.prod_attach, ← Finset.prod_attach J]
  congr 1
  · refine prod_congr (by simp) fun l _ ↦ ?_
    rw [ite_eq_right (mem_compl.mp l.property)]
  · refine prod_congr (by simp) fun l _ ↦ ?_
    rw [ite_eq_left l.property]

variable [DecidableEq L] [Fintype D]

theorem cbWard_site_mul (R T : L → Matrix (Fin k → D) (Fin k → D) ℂ) :
    cbWardSiteOp (fun l ↦ R l * T l) = cbWardSiteOp R * cbWardSiteOp T := by
  unfold cbWardSiteOp
  rw [Matrix.submatrix_mul_equiv, Matrix.rectKronecker_mul]

variable [DecidableEq D]

omit [DecidableEq L] [Fintype D] in
theorem cbWard_site_power (M : L → Matrix D D ℂ) :
    cbWardSiteOp (fun l ↦ tensorPow (k := k) (M l)) =
      rectKronecker (fun _ : Fin k ↦ rectKronecker M) := by
  ext x y
  simp only [cbWard_site_apply, tensorPow_apply, rectKronecker_apply]
  rw [Finset.prod_comm]

def cbWardEval (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) :=
  (rectKronecker A * cbWardSiteOp R).trace

def cbWardSpin (U : L → unitaryGroup D ℂ) (M : Matrix (L → D) (L → D) ℂ) :=
  (rectKronecker fun l ↦ (star (U l) : Matrix D D ℂ)) * M *
    (rectKronecker fun l ↦ (U l : Matrix D D ℂ))

def cbWardRotate (B : Matrix (Fin k → D) (Fin k → D) ℂ) (u : unitaryGroup D ℂ) :=
  tensorPow (u : Matrix D D ℂ) * B * tensorPow (star u : Matrix D D ℂ)

theorem cbWard_eval_rotate (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) (U : L → unitaryGroup D ℂ) :
    cbWardEval A (fun l ↦ cbWardRotate (R l) (U l)) =
      cbWardEval (fun v ↦ cbWardSpin U (A v)) R := by
  unfold cbWardEval cbWardRotate cbWardSpin
  rw [cbWard_site_mul, cbWard_site_mul, cbWard_site_power, cbWard_site_power,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc, Matrix.rectKronecker_mul]

def cbWardHaar (L D : Type*) [Fintype L] [Fintype D] [DecidableEq D] :=
  Measure.pi (fun _ : L ↦ unitaryHaar D)

omit [DecidableEq L] in
theorem cbWard_integrable_site (R : L → Matrix (Fin k → D) (Fin k → D) ℂ)
    (x y : Fin k → L → D) :
    Integrable (fun U ↦ cbWardSiteOp (fun l ↦ cbWardRotate (R l) (U l)) x y) (cbWardHaar L D) := by
  simp only [cbWard_site_apply]
  exact Integrable.fintype_prod (μ := fun _ : L ↦ unitaryHaar D)
    (f := fun l u ↦ cbWardRotate (R l) u (fun v ↦ x v l) (fun v ↦ y v l))
    fun l ↦ integrable_twirlIntegrand (R l) _ _

omit [DecidableEq L] in
theorem cbWard_integral_site (R : L → Matrix (Fin k → D) (Fin k → D) ℂ)
    (x y : Fin k → L → D) :
    (∫ U, cbWardSiteOp (fun l ↦ cbWardRotate (R l) (U l)) x y ∂cbWardHaar L D) =
      cbWardSiteOp (fun l ↦ unitaryTwirl (R l)) x y := by
  simp only [cbWard_site_apply]
  exact integral_fintype_prod_eq_prod (μ := fun _ : L ↦ unitaryHaar D)
    (fun l u ↦ cbWardRotate (R l) u (fun v ↦ x v l) (fun v ↦ y v l))

instance cbWard_probability : IsProbabilityMeasure (cbWardHaar L D) := by
  unfold cbWardHaar
  infer_instance

theorem cbWard_integrable_eval (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) :
    Integrable (fun U ↦ cbWardEval (fun v ↦ cbWardSpin U (A v)) R) (cbWardHaar L D) := by
  simp only [← cbWard_eval_rotate]
  simp only [cbWardEval, Matrix.trace, diag_apply, Matrix.mul_apply]
  refine integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ ?_
  exact (cbWard_integrable_site R y x).const_mul _

/-- The average of the jointly rotated inputs uses a single twirl per
leg, even for observables which mix different copies. -/
theorem cbWard_integral_eval (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) :
    (∫ U, cbWardEval (fun v ↦ cbWardSpin U (A v)) R ∂cbWardHaar L D) =
      cbWardEval A (fun l ↦ unitaryTwirl (R l)) := by
  simp only [← cbWard_eval_rotate]
  simp only [cbWardEval, Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum univ fun x _ ↦ integrable_finsetSum univ fun y _ ↦
    (cbWard_integrable_site R y x).const_mul (rectKronecker A x y)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum univ fun y _ ↦ (cbWard_integrable_site R y x).const_mul (rectKronecker A x y)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul, cbWard_integral_site]

theorem cbWard_average_test (J : Finset L) (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (C B : Matrix (Fin k → D) (Fin k → D) ℂ) :
    (∫ U, cbWardTest J (fun v ↦ cbWardSpin U (A v)) C B ∂cbWardHaar L D) =
      cbWardTest J A (unitaryTwirl C) (unitaryTwirl B) := by
  have h (l : L) : unitaryTwirl (if l ∈ J then C else B) =
      if l ∈ J then unitaryTwirl C else unitaryTwirl B := by split <;> rfl
  have ht := cbWard_integral_eval A (fun l ↦ if l ∈ J then C else B)
  simp only [cbWardEval, h, cbWard_site_observable] at ht
  exact ht

end PEPSProofs.ReadoutBorn

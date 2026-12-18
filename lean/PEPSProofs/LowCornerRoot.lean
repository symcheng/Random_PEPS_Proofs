import PEPSProofs.LowCornerProjection
import PEPSProofs.FrontierEndpointRotationLaw

/-! Twirling the physical rows of the same Gaussian sample before and
after the change of profile. The root trace is unchanged by this rotation. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)
open FrontierTracelessBasis (Direction numberedObservable)

open FrontierFive.Cut (rotateEndpointSample rotateEndpointSample_measurePreserving
  rotateEndpointSample_coordinate)

variable {I : Type*} [Fintype I] {k : ℕ}

theorem rotate_output [DecidableEq I] (E : unitaryGroup (Fin k) ℂ) (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    deletionRowOutput A (rotateEndpointSample (star E) g) =
      E.valᴴ * deletionRowOutput A g * E.val := by
  have he : deletionGaussianRows (rotateEndpointSample (star E) g) = E.valᴴ * deletionGaussianRows g := by
    ext r i
    exact rotateEndpointSample_coordinate (star E) g r i
  simp only [deletionRowOutput, he, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem rotate_trace [DecidableEq I] (E : unitaryGroup (Fin k) ℂ) (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    (deletionRowOutput A (rotateEndpointSample (star E) g)).trace =
      (deletionRowOutput A g).trace := by
  rw [rotate_output, Matrix.trace_mul_cycle,
    show E.val * E.valᴴ = 1 from Unitary.coe_mul_star_self E, Matrix.one_mul]

variable {D a o : ℕ} (es : List (Endpoint D))

def normalRows (T : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I))
    (j : BoundaryDirection es) :=
  (deletionRowOutput (partialTraceRight T) g).trace.re⁻¹ •
    deletionRowOutput (checkerboardSpectatorCoefficient es T U j) g

theorem normal_self {T : Joint es I} (ht : T.IsHermitian)
    (U : BoundarySample es) (g : Sample (Fin k × I)) (j : BoundaryDirection es) :
    (normalRows es T U g j).IsHermitian := by
  exact (output_hermitian (coeff_hermitian es ht U j) g).smul
    (show IsSelfAdjoint ((_ : ℝ)⁻¹) from by exact star_trivial _)

theorem normal_rotate [DecidableEq I] (T : Joint es I) (U : BoundarySample es)
    (g : Sample (Fin k × I)) (j : BoundaryDirection es) (E : unitaryGroup (Fin k) ℂ) :
    normalRows es T U (rotateEndpointSample (star E) g) j =
      E.valᴴ * normalRows es T U g j * E.val := by
  rw [normalRows, rotate_trace, rotate_output, normalRows, Matrix.mul_smul, Matrix.smul_mul]

def rowFactor (D a o : ℕ) :=
  (a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / (((a * D ^ o : ℕ) : ℝ) ^ 2 - 1)

def rootSum (a o : ℕ) (T R : Joint es I) (U : BoundarySample es)
    (g : Sample (Fin (a * D ^ o) × I)) (E : unitaryGroup (Fin (a * D ^ o)) ℂ) :=
  ∑ j, ∑ i : Fin o → Direction D, ‖checkerboardRootHaarReadout
    (normalRows es T U g j - normalRows es R U g j)
    (FrontierHaar.bathLift a (numberedObservable i)) E‖ ^ 2

theorem root_rotate [DecidableEq I] (T R : Joint es I) (U : BoundarySample es)
    (g : Sample (Fin (a * D ^ o) × I)) (E : unitaryGroup (Fin (a * D ^ o)) ℂ) :
    rootSum es a o T R U g E = rootSum es a o T R U (rotateEndpointSample (star E) g) 1 := by
  simp only [rootSum, checkerboardRootHaarReadout_eq_conjugated, normal_rotate,
    show (1 : unitaryGroup (Fin (a * D ^ o)) ℂ).val = 1 from rfl, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_sub, Matrix.sub_mul]

variable [NeZero D] [NeZero (a * D ^ o)]

theorem haar_mode (ho : 0 < o) (hk : 1 < a * D ^ o)
    {X : Matrix (Fin (a * D ^ o)) (Fin (a * D ^ o)) ℂ} (hx : X.IsHermitian) :
    let f (E : unitaryGroup (Fin (a * D ^ o)) ℂ) :=
      ∑ i : Fin o → Direction D, ‖checkerboardRootHaarReadout X
        (FrontierHaar.bathLift a (numberedObservable i)) E‖ ^ 2
    Integrable f (unitaryHaar (Fin (a * D ^ o))) ∧
      (∫ E, f E ∂unitaryHaar (Fin (a * D ^ o))) = rowFactor D a o * ‖tracelessPart X‖ ^ 2 := by
  intro f
  have hq := projected_hermitian hx
  have he := checkerboardRootHaar_numbered_probe_sum (D := D) ho hk X X hx hx
  have ht : (tracelessPart X * tracelessPart X).trace.re = ‖tracelessPart X‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hq.eq]
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, ht, f, rowFactor] using he

def centered (T R : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I)) [NeZero k] :=
  discrepancy es T R U g (deletionRowOutput (partialTraceRight T) g).trace.re
    (deletionRowOutput (partialTraceRight R) g).trace.re

theorem root_mean (ho : 0 < o) (hk : 1 < a * D ^ o)
    {T R : Joint es I} (ht : T.IsHermitian) (hr : R.IsHermitian) (U : BoundarySample es)
    (g : Sample (Fin (a * D ^ o) × I)) :
    let ν := unitaryHaar (Fin (a * D ^ o))
    Integrable (rootSum es a o T R U g) ν ∧
    (∫ E, rootSum es a o T R U g E ∂ν) = rowFactor D a o * centered es T R U g := by
  intro ν
  have hh (j : BoundaryDirection es) := haar_mode ho hk
    ((normal_self es ht U g j).sub (normal_self es hr U g j))
  unfold rootSum
  refine ⟨integrable_finsetSum _ fun j _ ↦ (hh j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hh j).1]
  unfold centered discrepancy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hh j).2, projected_sub, normalRows, normalRows, projected_real, projected_real]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero D] [NeZero (a * D ^ o)] in
theorem normal_measurable (T : Joint es I) {W : Ω → BoundarySample es}
    {g : Ω → Sample (Fin k × I)} (hW : Measurable W) (hg : Measurable g) (j : BoundaryDirection es) :
    Measurable fun q ↦ normalRows es T (W q) (g q) j := by
  have hm := output_measurable ((coefficient_continuous es T j).measurable.comp hW) hg
  have hz := ((cbSigned_measurable_trace (partialTraceRight T)).comp hg).inv
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ ?_
  exact hz.smul ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hm))

omit [NeZero D] [NeZero (a * D ^ o)] in
theorem root_measurable (T R : Joint es I) {W : Ω → BoundarySample es}
    {g : Ω → Sample (Fin (a * D ^ o) × I)} {E : Ω → unitaryGroup (Fin (a * D ^ o)) ℂ}
    (hW : Measurable W) (hg : Measurable g) (he : Measurable E) :
    Measurable fun q ↦ rootSum es a o T R (W q) (g q) (E q) := by
  refine Finset.measurable_fun_sum _ fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ ?_
  have hm (B : Joint es I) (l r) := (measurable_pi_apply r).comp
    ((measurable_pi_apply l).comp (normal_measurable es B hW hg j))
  have hu (l r) := (TensorPower.continuous_unitary_apply (Fin (a * D ^ o)) l r).measurable.comp he
  simp only [Function.comp_def] at hm hu
  simp only [checkerboardRootHaarReadout_eq_conjugated, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  fun_prop

abbrev Draw (es : List (Endpoint D)) (k : ℕ) (I : Type*) [Fintype I] :=
  BoundarySample es × Sample (Fin k × I)

abbrev drawLaw (es : List (Endpoint D)) (k : ℕ) (I : Type*) [Fintype I] :=
  (boundaryHaar es).prod (law (Fin k × I))

def reading (a o : ℕ) (T R : Joint es I) (q : Draw es (a * D ^ o) I) :=
  rootSum es a o T R q.1 q.2 1

theorem reading_bound [DecidableEq I] (ho : 0 < o) (hk : 1 < a * D ^ o)
    {T R : Joint es I} (ht : T.IsHermitian) (hr : R.IsHermitian)
    (hi : Integrable (fun q ↦ centered es T R q.1 q.2) (drawLaw es (a * D ^ o) I)) :
    Integrable (reading es a o T R) (drawLaw es (a * D ^ o) I) ∧
    (∫ q, reading es a o T R q ∂drawLaw es (a * D ^ o) I) ≤ rowFactor D a o *
      ∫ q, centered es T R q.1 q.2 ∂drawLaw es (a * D ^ o) I := by
  let μ := drawLaw es (a * D ^ o) I
  let ν := unitaryHaar (Fin (a * D ^ o))
  let F (p : unitaryGroup (Fin (a * D ^ o)) ℂ × Draw es (a * D ^ o) I) :=
    rootSum es a o T R p.2.1 p.2.2 p.1
  have hm : Measurable F := root_measurable es T R measurable_snd.fst measurable_snd.snd measurable_fst
  have hn (p) : 0 ≤ F p := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf := prod_upper_swap (ν := ν) hm hn (hi.const_mul (rowFactor D a o)) (ae_of_all _ fun q ↦
    let h := root_mean es ho hk ht hr q.1 q.2
    ⟨h.1, h.2.le⟩)
  let f := reading es a o T R
  have hmf : Measurable f := root_measurable es T R measurable_fst measurable_snd measurable_const
  have he (E : unitaryGroup (Fin (a * D ^ o)) ℂ) :
      Integrable (fun q ↦ F (E, q)) μ ↔ Integrable f μ := by
    have h := (MeasurePreserving.id (boundaryHaar es)).prod
      (rotateEndpointSample_measurePreserving (I := I) (star E))
    have hq : (fun q ↦ F (E, q)) = f ∘ Prod.map id (rotateEndpointSample (star E)) :=
      funext fun q ↦ root_rotate es T R q.1 q.2 E
    rw [hq]
    exact h.integrable_comp hmf.aestronglyMeasurable
  obtain ⟨E, hE⟩ := hf.1.prod_right_ae.exists
  refine ⟨(he E).mp hE, ?_⟩
  have hmean (E : unitaryGroup (Fin (a * D ^ o)) ℂ) :
      (∫ q, F (E, q) ∂μ) = ∫ q, f q ∂μ := by
    have h := (MeasurePreserving.id (boundaryHaar es)).prod
      (rotateEndpointSample_measurePreserving (I := I) (star E))
    have hq : (fun q ↦ F (E, q)) = f ∘ Prod.map id (rotateEndpointSample (star E)) :=
      funext fun q ↦ root_rotate es T R q.1 q.2 E
    have h₀ := integral_map h.aemeasurable hmf.aestronglyMeasurable
    rw [h.map_eq] at h₀
    rw [hq]
    exact h₀.symm
  have hb := hf.2
  rw [integral_prod _ hf.1, integral_const_mul] at hb
  change (∫ E, ∫ q, F (E, q) ∂μ ∂ν) ≤ _ at hb
  simp_rw [hmean] at hb
  rw [integral_const, probReal_univ, one_smul] at hb
  exact hb

end PEPSProofs.LowCorner

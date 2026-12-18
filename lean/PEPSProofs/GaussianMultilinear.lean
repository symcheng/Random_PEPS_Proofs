import PEPSProofs.GraphGaussian

/-! Nonvanishing for a multilinear sum with deterministic rows and independent
affine complex Gaussian rows. Used both for native Born sampling and for the
product background in `bias:eq:meanbackground`. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs

private theorem gaussian_linear_avoid {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℂ) (idx : J → I) (d : Sample I) (b : ℂ)
    (hd : (∑ j, c j * coordinate (idx j) d) ≠ 0) :
    ∀ᵐ x ∂law I, (∑ j, c j * coordinate (idx j) x) ≠ b := by
  let F (x : Sample I) : ℂ := ∑ j, c j * coordinate (idx j) x
  let phase := conj (F d)
  let a : Sample I := ∑ j : J, ∑ k : Fin 2,
    (((phase * c j) * coordinateCoefficients k).re) • coordinateVectors (idx j) k
  have hRe (x : Sample I) : (phase * F x).re = realField a x := by
    simp only [F, coordinate, linearField, Finset.mul_sum, ← mul_assoc]
    change Complex.reCLM _ = _
    simp only [map_sum, Complex.reCLM_apply, a, realField, sum_inner, real_inner_smul_left,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have ha : a ≠ 0 := by
    intro ha
    have h := hRe d
    change (conj (F d) * F d).re = realField a d at h
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ha] at h
    simp only [realField, inner_zero_left] at h
    exact hd (Complex.normSq_eq_zero.mp h)
  have hvar : ‖a‖₊ ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using ha)
  have hm : Measurable (realField a) := by unfold realField; fun_prop
  have hmp : MeasurePreserving (realField a) (law I) (gaussianReal 0 (‖a‖₊ ^ 2)) :=
    ⟨hm, realField_law a⟩
  let : NullSingletonClass (gaussianReal 0 (‖a‖₊ ^ 2)) := nullSingletonClass_gaussianReal hvar
  filter_upwards [hmp.quasiMeasurePreserving.ae (Measure.ae_ne _ (phase * b).re)] with x hx
  intro h
  apply hx
  rw [← hRe x, show F x = b from h]

private theorem gaussian_affine_nonzero {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℂ) (idx : J → I) (d : Sample I) (b s : ℂ) (hs : s ≠ 0)
    (hd : (∑ j, c j * coordinate (idx j) d) ≠ 0) :
    ∀ᵐ x ∂law I, (∑ j, c j * (b + s * coordinate (idx j) x)) ≠ 0 := by
  filter_upwards [gaussian_linear_avoid c idx d (-(∑ j, c j * b) / s) hd] with x hx
  intro h
  apply hx
  rw [eq_div_iff hs, mul_comm, Finset.mul_sum]
  simp only [mul_add, mul_left_comm (c _) s, Finset.sum_add_distrib] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

set_option maxHeartbeats 1500000 in
/-- If one deterministic tensor gives a nonzero multilinear sum, then replacing
any subset of its sites by independent shifted, scaled Gaussian tensors
preserves nonvanishing almost surely. Repeated coordinate indices are allowed. -/
theorem gaussian_partial_multilinear_nonzero {V I J : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] (idx : J → V → I) (d : Sample I)
    (b s : ℂ) (hs : s ≠ 0) (active : Finset V)
    (hd : (∑ j, ∏ v, coordinate (idx j v) d) ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : V ↦ law I),
      (∑ j, ∏ v, if v ∈ active then b + s * coordinate (idx j v) (x v)
        else coordinate (idx j v) d) ≠ 0 := by
  classical
  let μ := Measure.pi (fun _ : V ↦ law I)
  let ψ (U : Finset V) (x : V → Sample I) : ℂ :=
    ∑ j, ∏ v, if v ∈ U then b + s * coordinate (idx j v) (x v) else coordinate (idx j v) d
  have hM (U : Finset V) : Measurable (ψ U) := by
    refine Finset.measurable_fun_sum _ fun j _ ↦ Finset.measurable_fun_prod _ fun v _ ↦ ?_
    have hcoord : Measurable (coordinate (idx j v)) := by
      unfold coordinate linearField realField
      fun_prop
    by_cases hv : v ∈ U
    · simp only [ite_eq_left hv]
      exact measurable_const.add (measurable_const.mul (hcoord.comp (measurable_pi_apply v)))
    · simpa only [ite_eq_right hv] using
        (measurable_const : Measurable (fun _ : V → Sample I ↦ coordinate (idx j v) d))
  have hAE (U : Finset V) : ∀ᵐ x ∂μ, ψ U x ≠ 0 := by
    induction U using Finset.induction_on with
    | empty =>
      exact ae_of_all μ fun x ↦ by simpa only [ψ, Finset.notMem_empty, ite_false] using hd
    | insert v U hv ih =>
      let Rest := {w : V // w ≠ v} → Sample I
      let μr := Measure.pi (fun _ : {w : V // w ≠ v} ↦ law I)
      let e : (V → Sample I) ≃ᵐ Rest × Sample I := splitFreshVertex (A := fun _ ↦ Sample I) v
      have hmp : MeasurePreserving e μ (μr.prod (law I)) :=
        splitFreshVertex_measurePreserving (fun _ : V ↦ law I) v
      have hOld : ∀ᵐ r ∂μr, ∀ᵐ a ∂law I, ψ U (e.symm (r, a)) ≠ 0 :=
        Measure.ae_ae_of_ae_prod ((hmp.symm e).quasiMeasurePreserving.ae ih)
      have hMeas : MeasurableSet {z : Rest × Sample I | ψ (insert v U) (e.symm z) ≠ 0} :=
        ((measurableSet_singleton (0 : ℂ)).preimage ((hM (insert v U)).comp e.symm.measurable)).compl
      have hProd : ∀ᵐ z ∂μr.prod (law I), ψ (insert v U) (e.symm z) ≠ 0 := by
        apply (Measure.ae_prod_iff_ae_ae hMeas).2
        filter_upwards [hOld] with r hr
        let c (j : J) := ∏ w ∈ (Finset.univ : Finset V).erase v,
          if w ∈ U then b + s * coordinate (idx j w) (e.symm (r, d) w) else coordinate (idx j w) d
        have hSplit (W : Finset V) (hW : ∀ w ≠ v, w ∈ W ↔ w ∈ U) (a : Sample I) :
            ψ W (e.symm (r, a)) = ∑ j, c j *
              (if v ∈ W then b + s * coordinate (idx j v) a else coordinate (idx j v) d) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
          congr 1
          · apply Finset.prod_congr rfl
            intro w hw
            have hne := (Finset.mem_erase.mp hw).1
            have h1 : e.symm (r, a) w = r ⟨w, hne⟩ :=
              splitFreshVertex_symm_off_root (A := fun _ : V ↦ Sample I) v (r, a) ⟨w, hne⟩
            have h2 : e.symm (r, d) w = r ⟨w, hne⟩ :=
              splitFreshVertex_symm_off_root (A := fun _ : V ↦ Sample I) v (r, d) ⟨w, hne⟩
            simp only [hW w hne, h1, h2]
          · have hroot : e.symm (r, a) v = a :=
              splitFreshVertex_symm_root (A := fun _ : V ↦ Sample I) v (r, a)
            rw [hroot]
        have hD : (∑ j, c j * coordinate (idx j v) d) ≠ 0 := by
          obtain ⟨a, ha⟩ := hr.exists
          rw [hSplit U (fun w _ ↦ Iff.rfl) a] at ha
          simpa only [ite_eq_right hv] using ha
        filter_upwards [gaussian_affine_nonzero c (fun j ↦ idx j v) d b s hs hD] with a ha
        rw [hSplit (insert v U) (fun w hne ↦ by simp [hne]) a]
        simpa only [ite_eq_left (Finset.mem_insert_self v U)] using ha
      filter_upwards [hmp.quasiMeasurePreserving.ae hProd] with x hx
      simpa only [e.symm_apply_apply] using hx
  exact hAE active

end PEPSProofs

import PEPSProofs.CheckerboardSevenPointOrder

/-! A finite family of incoming edge states with its product Gaussian law. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained
open TracedDimer (singleMoment)

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]

abbrev Draws (I : Type*) := I → Sample (Leg 7)

abbrev familyLaw (I : Type*) [Fintype I] : Measure (Draws I) := Measure.pi fun _ ↦ law (Leg 7)

abbrev LabelsOf (I : Type*) (d : ℕ) := I → Fin d

def family (z : Draws I) : Input (LabelsOf I 7) (LabelsOf I 2) :=
  WithLp.toLp 2 fun t ↦ ∏ i, link (z i) (t.1 i,t.2 i)

omit [DecidableEq I] in
theorem family_measurable : Measurable (family (I := I)) := by
  unfold family
  apply (PiLp.continuous_toLp 2 (fun _ : LabelsOf I 7 × LabelsOf I 2 ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ Finset.measurable_fun_prod _ fun i _ ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 7 × Fin 2 ↦ ℂ) (t.1 i,t.2 i)).measurable.comp
    (measurable_link.comp (measurable_pi_apply i))

theorem family_norm (z : Draws I) :
    ‖family z‖ ^ 2 = ∏ i, ‖link (z i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [family, PiLp.toLp_apply, norm_prod, ← Finset.prod_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    (Fintype.prod_sum (fun i p ↦ ‖link (z i) (b i,p)‖ ^ 2)).symm

theorem family_unit : ∀ᵐ z ∂familyLaw I, ‖family z‖ = 1 := by
  have h (i : I) : ∀ᵐ z ∂familyLaw I, ‖link (z i)‖ = 1 :=
    (measurePreserving_eval (fun _ : I ↦ law (Leg 7)) i).quasiMeasurePreserving.ae
      (link_unit (by decide))
  filter_upwards [ae_all_iff.mpr h] with z hz
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, family_norm]
  simp [hz]

def familyCost (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :=
  ∫⁻ z, pointMoment a (8 / 3) (family z) ∂familyLaw I

theorem family_cost_measurable (a : ℕ) :
    Measurable (fun z : Draws I ↦ pointMoment a (8 / 3) (family z)) := by
  exact (measurable_pointMoment a (8 / 3)).comp family_measurable

omit [DecidableEq I] [DecidableEq N] in
theorem rename_family (e : I ≃ N) (z : Draws I) (b : LabelsOf I 7) (j : LabelsOf I 2) :
    family z (b,j) =
      family (fun n ↦ z (e.symm n)) ((fun n ↦ b (e.symm n)),fun n ↦ j (e.symm n)) := by
  exact (e.symm.prod_comp (fun i ↦ link (z i) (b i,j i))).symm

omit [DecidableEq I] [DecidableEq N] in
theorem rename_preserving (e : I ≃ N) :
    MeasurePreserving (fun z n ↦ z (e.symm n)) (familyLaw I) (familyLaw N) := by
  have he : (fun (z : Draws I) n ↦ z (e.symm n)) =
      (MeasurableEquiv.piCongrLeft (fun _ : N ↦ Sample (Leg 7)) e :
        Draws I → Draws N) := by
    funext z n
    obtain ⟨i,rfl⟩ := e.surjective n
    rw [Equiv.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ : N ↦ law (Leg 7)) e

theorem family_order (e : I ≃ N) (a : ℕ) : familyCost I a = familyCost N a := by
  have hp := rename_preserving e
  refine Eq.trans ?_ (hp.lintegral_comp (family_cost_measurable (I := N) a))
  refine lintegral_congr fun z ↦ moment_order (e.arrowCongr (Equiv.refl (Fin 7)))
    (e.arrowCongr (Equiv.refl (Fin 2))) (family z) (family (fun n ↦ z (e.symm n))) ?_ a (8 / 3)
  exact rename_family e z

end PEPSProofs.ReadoutBorn.SevenBoundary

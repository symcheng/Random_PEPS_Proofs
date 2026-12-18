import PEPSProofs.CheckerboardSevenGraphPairNative
import PEPSProofs.CheckerboardSevenGraphPairSamples
import PEPSProofs.CheckerboardSevenPointFamily

/-! Reorder the black inputs and their purifying indices without moving the internal bond. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B J P Q : Type*} [Fintype B] [Fintype J] [Fintype P] [Fintype Q] {a b : ℕ}

theorem array_reindex (e : B ≃ P) (f : J ≃ Q)
    (ψ : Input B J) (φ : Input P Q) (he : ∀ i j, ψ (i,j) = φ (e i,f j))
    (z : Sample (Fin b × Fin 7)) (x : Sample (Fin a × (Fin 7 × P))) :
    arrayEnergy ψ z (reindexSample ((Equiv.refl (Fin a)).prodCongr
      ((Equiv.refl (Fin 7)).prodCongr e).symm) x) = arrayEnergy φ z x := by
  unfold arrayEnergy pairEnergy
  refine congrArg (· / ((a : ℝ) * b * 7)) (raw_order ((Equiv.refl (Fin 7)).prodCongr e)
    ((Equiv.refl (Fin b × Unit)).prodCongr f) _ _ ?_ x)
  rintro ⟨d,i⟩ ⟨m,j⟩
  exact congrArg (_ * ·) (he i j)

theorem array_order (e : B ≃ P) (f : J ≃ Q)
    (ψ : Input B J) (φ : Input P Q) (he : ∀ i j, ψ (i,j) = φ (e i,f j)) (a b : ℕ) (r : ℝ) :
    arrayMoment a b r ψ = arrayMoment a b r φ := by
  have hg := reindexSample_measurePreserving ((Equiv.refl (Fin a)).prodCongr
    ((Equiv.refl (Fin 7)).prodCongr e).symm)
  refine (pull_twice (MeasurePreserving.id (law (Fin b × Fin 7))) hg
    (array_joint a b r ψ)).symm.trans ?_
  exact lintegral_congr fun z ↦ lintegral_congr fun x ↦
    congrArg _ (array_reindex e f ψ φ he z x)

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]

def arrayFamily (I : Type*) [Fintype I] [DecidableEq I] (a b : ℕ) :=
  ∫⁻ z, arrayMoment a b (8 / 3) (family z) ∂familyLaw I

theorem array_family_order (e : I ≃ N) (a b : ℕ) : arrayFamily I a b = arrayFamily N a b := by
  have hm : Measurable (fun z : Draws N ↦ arrayMoment a b (8 / 3) (family z)) :=
    (measurable_arrayMoment _ _ _).comp family_measurable
  refine Eq.trans ?_ ((rename_preserving e).lintegral_comp hm)
  refine lintegral_congr fun z ↦ array_order (e.arrowCongr (Equiv.refl (Fin 7)))
    (e.arrowCongr (Equiv.refl (Fin 2))) (family z) (family (fun n ↦ z (e.symm n))) ?_ a b (8 / 3)
  exact rename_family e z

open SevenGiftCertificate.Retained

theorem array_vacuum (a b : ℕ) :
    arrayFamily (Fin 0) a b = arrayMoment a b (8 / 3) vacuum := by
  have he (z : Draws (Fin 0)) : arrayMoment a b (8 / 3) (family z) =
      arrayMoment a b (8 / 3) vacuum := by
    refine array_order (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) _ _ ?_ _ _ _
    intro i j
    simp [family,vacuum]
  simp_rw [arrayFamily, he]
  simp

theorem array_link (a b : ℕ) :
    arrayFamily (Fin 1) a b = ∫⁻ y, arrayMoment a b (8 / 3) (link y) ∂law (Leg 7) := by
  have hp := measurePreserving_eval (fun _ : Fin 1 ↦ law (Leg 7)) (0 : Fin 1)
  refine Eq.trans ?_ (hp.lintegral_comp ((measurable_arrayMoment a b (8 / 3)).comp measurable_link))
  refine lintegral_congr fun z ↦ array_order (Equiv.funUnique (Fin 1) (Fin 7))
    (Equiv.funUnique (Fin 1) (Fin 2)) (family z) (link (z 0)) ?_ _ _ _
  intro i j
  simp only [family, PiLp.toLp_apply, Fintype.prod_unique]
  rfl

theorem array_links (a b : ℕ) :
    arrayFamily (Fin 2) a b = ∫⁻ y, arrayMoment a b (8 / 3) (attach (link y.2) (link y.1))
      ∂(law (Leg 7)).prod (law (Leg 7)) := by
  have hp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ law (Leg 7))
  have hm : Measurable (fun y : Twins 7 ↦ attach (link y.2) (link y.1)) := by
    unfold attach
    apply (PiLp.continuous_toLp 2 (fun _ : (Fin 7 × Fin 7) × Fin 2 × Fin 2 ↦ ℂ)).measurable.comp
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_twoLinks.eval_matrix (i := i.1) (j := i.2))
  refine Eq.trans ?_ (hp.lintegral_comp ((measurable_arrayMoment a b (8 / 3)).comp hm))
  refine lintegral_congr fun z ↦ array_order (finTwoArrowEquiv (Fin 7))
    (finTwoArrowEquiv (Fin 2)) (family z) (attach (link (z 1)) (link (z 0))) ?_ _ _ _
  intro i j
  simp only [family, PiLp.toLp_apply, Fin.prod_univ_two]
  rfl

theorem count_arrays (I : Type*) [Fintype I] [DecidableEq I] (hi : Fintype.card I ≤ 2)
    (ha : 0 < a) (hb : 0 < b) :
    arrayFamily I a b = SevenGiftCertificate.TracedDimer.dimerMoment a b (Fintype.card I) := by
  rw [array_family_order (Fintype.equivFin I)]
  generalize Fintype.card I = k at *
  interval_cases k
  · exact (array_vacuum _ _).trans (zero_array ha hb)
  · exact (array_link _ _).trans (one_array ha hb)
  · exact (array_links _ _).trans (two_array ha hb)

end PEPSProofs.ReadoutBorn.SevenBoundary

import PEPSProofs.CheckerboardSevenPointGifts

/-! Relabel both the incoming virtual indices and the purifying records without changing the moment. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B J P Q : Type*} [Fintype B] [Fintype J] [Fintype P] [Fintype Q] {a : ℕ}

theorem raw_order (e : B ≃ P) (f : J ≃ Q)
    (ψ : Input B J) (φ : Input P Q) (he : ∀ b j, ψ (b,j) = φ (e b,f j))
    (x : Sample (Fin a × P)) :
    energy (rawRows (reindexSample ((Equiv.refl (Fin a)).prodCongr e.symm) x)) ψ =
      energy (rawRows x) φ := by
  rw [energy_eq, energy_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← e.sum_comp]
  simp only [rawRows, coordinate_reindexSample, he, Equiv.prodCongr_symm,
    Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]

theorem moment_order (e : B ≃ P) (f : J ≃ Q)
    (ψ : Input B J) (φ : Input P Q) (he : ∀ b j, ψ (b,j) = φ (e b,f j)) (a : ℕ) (r : ℝ) :
    pointMoment a r ψ = pointMoment a r φ := by
  have hp := reindexSample_measurePreserving ((Equiv.refl (Fin a)).prodCongr e.symm)
  refine (hp.lintegral_comp (point_measurable a r ψ)).symm.trans ?_
  refine lintegral_congr fun x ↦ congrArg (readoutInverseEnergy r) ?_
  rw [raw_order e f ψ φ he]

theorem measurable_pointMoment (a : ℕ) (r : ℝ) :
    Measurable (pointMoment (B := B) (J := J) a r) := by
  have hm : Measurable (fun p : Input B J × Sample (Fin a × B) ↦
      readoutInverseEnergy r (energy (rawRows p.2) p.1 / (a : ℝ))) := by
    apply (measurable_readoutInverseEnergy r).comp
    simp only [energy_eq, rawRows, coordinate_apply]
    fun_prop
  exact hm.lintegral_prod_right'

end PEPSProofs.ReadoutBorn.SevenBoundary

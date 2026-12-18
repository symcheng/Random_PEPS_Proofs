import PEPSProofs.CheckerboardSevenFanGift
import PEPSProofs.CheckerboardSevenRetainedReceiver

/-! The exact integrated cost of receiving a joint density and sending a new direction. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {a b m n : ℕ} {R I : Type*} [Fintype R] [Fintype I]
  {X : Type*} [MeasurableSpace X]
  {M : X → Matrix I R ℂ} {A : X → Matrix I I ℂ}

abbrev arrivals (ν : Measure X) (I : Type*) [Fintype I] (a : ℕ) :=
  ν.prod (law (Fin a × (Fin 7 × I)))

def fed (e : Fin 7 × Fin m ≃ Fin n) (a b : ℕ) (M : X → Matrix I R ℂ)
    (t : X × Sample (Fin a × (Fin 7 × I))) :=
  wide e a b (absorb (M t.1) t.2)

theorem measurable_fed (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (hM : Measurable M) (a : ℕ) (r : ℝ) :
    Measurable (fun t ↦ cost (fed e a b M t) r) := by
  exact measurable_wide_cost (measurable_absorb (hM.comp measurable_fst) measurable_snd) e h a r

theorem fed_cost (ν : Measure X) [SFinite ν]
    (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b) (a : ℕ) (r : ℝ)
    (hA : Measurable A) (hG : ∀ y, M y * (M y)ᴴ = A y) :
    (∫⁻ t, cost (fed e a b M t) r ∂arrivals ν I a) =
      TracedDimer.moment ν A r a b := by
  let f (z : TracedDimer.Draw I X a b) := readoutInverseEnergy r (TracedDimer.energy A z)
  have hf : Measurable f := (measurable_readoutInverseEnergy r).comp
    (TracedDimer.measurable_energy (fun _ _ ↦ hA.eval_matrix))
  have hp := ((measurePreserving_prodAssoc (law (Fin b × Fin 7)) ν
    (law (Fin a × (Fin 7 × I)))).symm MeasurableEquiv.prodAssoc).comp
      Measure.measurePreserving_swap
  refine Eq.trans ?_ (hp.lintegral_comp hf)
  refine Eq.trans ?_ (lintegral_prod _ (hf.comp hp.measurable).aemeasurable).symm
  apply lintegral_congr
  intro t
  rw [fed, wide_cost e h]
  simp_rw [absorb_trace, hG]
  rfl

end PEPSProofs.ReadoutBorn.SevenBoundary

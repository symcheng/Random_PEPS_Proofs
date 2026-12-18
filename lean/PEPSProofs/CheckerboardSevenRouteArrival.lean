import PEPSProofs.CheckerboardSevenRouteDeposit

/-! Reinsert a fresh independent link into the Gaussian average of the remaining graph. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I : Type*} [Fintype I]

def peelLabel (I X : Type*) : ((Unit ⊕ I) → X) ≃ X × (I → X) :=
  (Equiv.sumArrowEquivProdArrow Unit I X).trans
    ((Equiv.funUnique Unit X).prodCongr (Equiv.refl _))

theorem peel_family (z : Draws (Unit ⊕ I)) (b : LabelsOf (Unit ⊕ I) 7)
    (j : LabelsOf (Unit ⊕ I) 2) :
    family z (b,j) = attach (family (fun i ↦ z (.inr i))) (link (z (.inl ())))
      (peelLabel I _ b,peelLabel I _ j) := by
  simp only [family, PiLp.toLp_apply, Fintype.prod_sum_type, Fintype.prod_unique, attach]
  rfl

theorem peel_integral {F : Draws (Unit ⊕ I) → ℝ≥0∞} (hm : Measurable F)
    {f : Draws I × Sample (Leg 7) → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ z, F z = f (fun i ↦ z (.inr i),z (.inl ()))) :
    (∫⁻ z, F z ∂familyLaw (Unit ⊕ I)) = ∫⁻ w, f w ∂(familyLaw I).prod (law (Leg 7)) := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine (split_integral (Equiv.refl (Unit ⊕ I)) hm (f := fun x y ↦ f (y, x ())) he).trans ?_
  refine lintegral_congr fun y ↦ ?_
  exact (measurePreserving_eval (fun _ : Unit ↦ law (Leg 7)) ()).lintegral_comp
    (hf.comp measurable_prodMk_left)

variable [DecidableEq I]

theorem family_integrand (e : I ↪ Rim G S) (T : Finset V)
    (h : V → Option (Fin 2)) (U : Finset V) :
    Measurable (fun z : Draws I ↦ moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G S) (port (registered T e)) (scaleAt 7 (powers G S T))
        (effectWeight 0 h) U) (8 / 3) (family z)) := by
  exact (measurable_moment (kernel_measurable (port (registered T e)) _ _ _) _).comp family_measurable

theorem stocked_arrival (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (a : Seam G R S) (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T))
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T (addArrival hd a e he) h U =
      pendingMoment (deposit a (registered T e)) (scaleAt 7 (powers G S T)) h U
        ((familyLaw I).prod (law (Leg 7))) (fun _ ↦ 1)
        (fun w ↦ attach (family w.1) (link w.2)) := by
  rw [stocked_integral]
  simp only [pendingMoment, one_mul]
  refine peel_integral (I := I) (family_integrand (addArrival hd a e he) T h U) ?_ ?_
  · exact (measurable_moment (kernel_measurable (port (deposit a (registered T e)))
      _ _ _) _).comp (attach_joint family_measurable)
  intro z
  refine align_moment (Equiv.refl _) (peelLabel I _) (peelLabel I _) ?_ _ _ ?_ _ _ _
  · exact arrival_labels hr hs hd a e he
  · exact peel_family z

def stockedPair (T : Finset V) (e : I ↪ Rim G S) (h : V → Option (Fin 2)) :=
  stocked T e h Finset.univ * stocked T e (fun _ ↦ none) Finset.univ

theorem stocked_step (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (a : Seam G R S) (e : I ↪ Rim G S) (he : ∀ i, (e i).val ∉ bonds G S (R ∪ T))
    (h : V → Option (Fin 2)) :
    stockedPair T (addArrival hd a e he) h =
      restPair (deposit a (registered T e)) (scaleAt 7 (powers G S T)) h Finset.univ Finset.univ
        ((familyLaw I).prod (law (Leg 7))) (fun _ ↦ 1)
        (fun w ↦ attach (family w.1) (link w.2)) := by
  rw [stockedPair, stocked_arrival hr hs hd, stocked_arrival hr hs hd]
  rfl

end PEPSProofs.ReadoutBorn.SevenBoundary

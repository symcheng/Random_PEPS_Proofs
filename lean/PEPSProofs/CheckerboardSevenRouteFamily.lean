import PEPSProofs.CheckerboardSevenGraphPairTriple

/-! Separate a finite family of incoming Gaussian links into two independent families. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

def splitLabels {X : Type*} (p : I ⊕ J ≃ N) : (N → X) ≃ (I → X) × (J → X) :=
  (p.symm.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow I J X)

theorem split_family (p : I ⊕ J ≃ N) (z : Draws N) (b : LabelsOf N 7) (j : LabelsOf N 2) :
    family z (b,j) = attach (family (splitLabels p z).2) (family (splitLabels p z).1)
      (splitLabels p b, splitLabels p j) := by
  rw [rename_family p.symm z b j]
  simp only [family, PiLp.toLp_apply, Fintype.prod_sum_type, attach]
  rfl

variable {K M B P F Q : Type*} [Fintype K] [Fintype M] [Fintype B] [Fintype P]
    [Fintype F] [Fintype Q]

theorem align_moment {L : K → B → Rim G R → Fin 7} {H : M → P → Rim G R → Fin 7}
    (k : K ≃ M) (b : B ≃ P) (f : F ≃ Q)
    (hl : ∀ i j, L i j = H (k i) (b j)) (ψ : Input B F) (φ : Input P Q)
    (he : ∀ j t, ψ (j,t) = φ (b j,f t))
    (s : ℂ) (h : V → Option (Fin 2)) (U : Finset V) :
    moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G R) (port L) s (effectWeight 0 h) U) (8 / 3) ψ =
    moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G R) (port H) s (effectWeight 0 h) U) (8 / 3) φ := by
  rw [← net_moment, ← net_moment]
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy _) ?_
  rw [energy_eq, energy_eq, ← (k.prodCongr (Equiv.refl (Output G 7 R))).sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← b.sum_comp]
  rcases o with ⟨m,σ⟩
  simp only [he, net, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hl]

theorem split_integral (p : I ⊕ J ≃ N) {F : Draws N → ℝ≥0∞} (hm : Measurable F)
    {f : Draws I → Draws J → ℝ≥0∞}
    (he : ∀ z, F z = f (splitLabels p z).1 (splitLabels p z).2) :
    (∫⁻ z, F z ∂familyLaw N) = ∫⁻ y, ∫⁻ x, f x y ∂familyLaw I ∂familyLaw J := by
  have hs : MeasurePreserving (splitLabels p).symm
      ((familyLaw I).prod (familyLaw J)) (familyLaw N) := by
    exact (rename_preserving p).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ J ↦ law (Leg 7))
  refine (hs.lintegral_comp hm).symm.trans ((lintegral_prod_symm _
    (hm.comp hs.measurable).aemeasurable).trans ?_)
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [Function.comp_apply, he, Equiv.apply_symm_apply]

variable [DecidableEq I] [DecidableEq J] [DecidableEq N]

def stocked (T : Finset V) (e : I ↪ Rim G R)
    (h : V → Option (Fin 2)) (U : Finset V) :=
  pendingMoment (registered T e) (scaleAt 7 (powers G R T)) h U (familyLaw I)
    (fun _ ↦ 1) family

theorem stocked_integral (T : Finset V) (e : I ↪ Rim G R)
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T e h U = ∫⁻ z, moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G R) (port (registered T e)) (scaleAt 7 (powers G R T))
        (effectWeight 0 h) U) (8 / 3) (family z) ∂familyLaw I := by
  simp only [stocked, pendingMoment, one_mul]

theorem stocked_split (e : N ↪ Rim G R) (p : I ⊕ J ≃ N)
    (k : Records G 7 R T ≃ K)
    (L : K → LabelsOf I 7 × LabelsOf J 7 → Rim G R → Fin 7)
    (hl : ∀ i j, registered T e i j = L (k i) (splitLabels p j))
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T e h U = ∫⁻ y, ∫⁻ x, moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G R) (port L) (scaleAt 7 (powers G R T)) (effectWeight 0 h) U)
      (8 / 3) (attach (family y) (family x)) ∂familyLaw I ∂familyLaw J := by
  rw [stocked_integral]
  refine split_integral p ?_ ?_
  · exact (measurable_moment (kernel_measurable (port (registered T e)) _ _ _) _).comp family_measurable
  exact fun z ↦ align_moment k (splitLabels p) (splitLabels p) hl _ _ (split_family p z) _ _ _

end PEPSProofs.ReadoutBorn.SevenBoundary

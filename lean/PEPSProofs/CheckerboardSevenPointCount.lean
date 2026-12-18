import PEPSProofs.CheckerboardSevenPointFamily
import PEPSProofs.CheckerboardSevenPointDegree

/-! The relevant edge family has cardinality at most two, independently of its ordering. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained
open TracedDimer (singleMoment)

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]

variable {a : ℕ}

theorem empty_family (ha : 0 < a) : familyCost (Fin 0) a = singleMoment a 0 := by
  have he (z : Draws (Fin 0)) : pointMoment a (8 / 3) (family z) = pointMoment a (8 / 3) vacuum := by
    refine moment_order (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) _ _ ?_ _ _
    intro b j
    simp [family, vacuum]
  simp_rw [familyCost, he, zero_point ha]
  simp

theorem one_family (ha : 0 < a) : familyCost (Fin 1) a = singleMoment a 1 := by
  have hp := measurePreserving_eval (fun _ : Fin 1 ↦ law (Leg 7)) (0 : Fin 1)
  rw [← one_point ha]
  refine Eq.trans ?_ (hp.lintegral_comp ((measurable_pointMoment a (8 / 3)).comp measurable_link))
  refine lintegral_congr fun z ↦ moment_order (Equiv.funUnique (Fin 1) (Fin 7))
    (Equiv.funUnique (Fin 1) (Fin 2)) (family z) (link (z 0)) ?_ _ _
  intro b j
  simp only [family, PiLp.toLp_apply, Fintype.prod_unique]
  rfl

theorem two_family (ha : 0 < a) : familyCost (Fin 2) a = singleMoment a 2 := by
  have hp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ law (Leg 7))
  have hm : Measurable (fun y : Twins 7 ↦ attach (link y.2) (link y.1)) := by
    unfold attach
    apply (PiLp.continuous_toLp 2 (fun _ : (Fin 7 × Fin 7) × Fin 2 × Fin 2 ↦ ℂ)).measurable.comp
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_twoLinks.eval_matrix (i := i.1) (j := i.2))
  rw [← two_point ha]
  refine Eq.trans ?_ (hp.lintegral_comp ((measurable_pointMoment a (8 / 3)).comp hm))
  refine lintegral_congr fun z ↦ moment_order (finTwoArrowEquiv (Fin 7))
    (finTwoArrowEquiv (Fin 2)) (family z) (attach (link (z 1)) (link (z 0))) ?_ _ _
  intro b j
  simp only [family, PiLp.toLp_apply, Fin.prod_univ_two]
  rfl

theorem count_family (I : Type*) [Fintype I] [DecidableEq I]
    (hi : Fintype.card I ≤ 2) (ha : 0 < a) :
    familyCost I a = singleMoment a (Fintype.card I) := by
  rw [family_order (Fintype.equivFin I)]
  generalize Fintype.card I = n at *
  interval_cases n
  · exact empty_family ha
  · exact one_family ha
  · exact two_family ha

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}

theorem active_family (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {L : Records G 7 {v} T → LabelsOf I 7 → Rim G {v} → Fin 7} (hL : Distinct L)
    (hz : ∀ k b, plug (R := {v}) (S := S) (fun _ ↦ 0) (L k b) = L k b)
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (hi : Fintype.card I ≤ 2) :
    (∫⁻ z, blockCost {v} S L (scaleAt 7 (powers G {v} T + (bonds G {v} S).card))
      (effectWeight 0 h) U (8 / 3) (family z) ∂familyLaw I) =
        singleMoment (rowCount (h v) * 7 ^ supportDegree G (S ∪ T) v) (Fintype.card I) := by
  simp_rw [active_cost hr hs hd hL hz h U hv]
  exact count_family I hi (Nat.mul_pos (rows_pos _) (by positivity))

end PEPSProofs.ReadoutBorn.SevenBoundary

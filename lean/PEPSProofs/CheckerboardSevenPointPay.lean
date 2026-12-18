import PEPSProofs.CheckerboardSevenPointEdges
import PEPSProofs.CheckerboardSevenPointIdle
import PEPSProofs.CheckerboardSevenPointPrice

/-! The graph singleton obeys the two prices at the same incoming edges and support degree. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {v : V} {I : Type*} [Fintype I] [DecidableEq I]
  {b : CheckerboardSevenBlock}

def pointBill (S T : Finset V) (e : I ↪ Rim G {v}) (h : V → Option (Fin 2)) (U : Finset V) :=
  ∫⁻ z, blockCost {v} S (registered T e) (scaleAt 7 (powers G {v} T + (bonds G {v} S).card))
    (effectWeight 0 h) U (8 / 3) (family z) ∂familyLaw I

theorem point_active (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (hk : Fintype.card I ≤ 2) :
    pointBill S T e h U =
      singleMoment (rowCount (h v) * 7 ^ supportDegree G (S ∪ T) v) (Fintype.card I) := by
  exact active_family hr hs hd (registered_separate hr e he)
    (registered_zero hr hs hd e he) h U hv hk

theorem point_idle (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∉ U) :
    pointBill S T e h U = 1 := by
  exact idle_average hr hs hd (registered_separate hr e he)
    (registered_zero hr hs hd e he) (effectWeight 0 h) U hv _ family_unit

theorem point_mixed (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (h : V → Option (Fin 2)) (U : Finset V) (hq : h v = none ∨ b.blackCount = 1) :
    pointBill S T e h U ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b (Fintype.card I) : ℝ) := by
  by_cases hv : v ∈ U
  · rw [point_active hr hs hd e he h U hv (point_capacity hb hk), hi]
    exact mixed_point_price hb hk _ hq
  rw [point_idle hr hs hd e he h U hv]
  exact (point_le hb hk).1.trans (point_le hb hk).2

theorem point_traced (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity) (U : Finset V) :
    pointBill S T e (fun _ ↦ none) U ≤ ENNReal.ofReal (tracedTarget b (Fintype.card I) : ℝ) := by
  by_cases hv : v ∈ U
  · rw [point_active hr hs hd e he _ U hv (point_capacity hb hk), hi]
    exact traced_point_price hb hk
  rw [point_idle hr hs hd e he _ U hv]
  exact (point_le hb hk).1

theorem point_joint (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (h : V → Option (Fin 2)) (U W : Finset V) (hq : h v = none ∨ b.blackCount = 1) :
    pointBill S T e h U ^ (3 / 8 : ℝ) *
        pointBill S T e (fun _ ↦ none) W ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (operationCharge b (Fintype.card I) : ℝ)) := by
  have h₁ := point_mixed hr hs hd e he hb hi hk h U hq
  have h₂ := point_traced hr hs hd e he hb hi hk W
  have hq' : (0 : ℝ) ≤ 3 / 8 := by norm_num
  exact (mul_le_mul' (ENNReal.rpow_le_rpow h₁ hq') (ENNReal.rpow_le_rpow h₂ hq')).trans
    (operation_price b hk)

end PEPSProofs.ReadoutBorn.SevenBoundary

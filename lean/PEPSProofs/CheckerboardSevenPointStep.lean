import PEPSProofs.CheckerboardSevenPointPay
import PEPSProofs.CheckerboardSevenSplicePass

/-! A weighted graph continuation after charging a single site. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {v : V} {I : Type*} [Fintype I] [DecidableEq I]
  {b : CheckerboardSevenBlock}
  {M P Q : Type*} [Fintype M] [Fintype P] [Fintype Q]
  {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℝ≥0∞} {φ : Y → Input P Q}

def pendingMoment (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U : Finset V) (μ : Measure Y)
    (g : Y → ℝ≥0∞) (φ : Y → Input P Q) :=
  ∫⁻ y, g y * moment (gaussianGraphLaw G 7 2)
    (kernel (RegionCut G S) (port H) t (effectWeight 0 h) U) (8 / 3) (φ y) ∂μ

def pointLaunch (T : Finset V) (e : I ↪ Rim G {v}) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U : Finset V) (μ : Measure Y)
    (g : Y → ℝ≥0∞) (φ : Y → Input P Q) :=
  ∫⁻ y, g y * (∫⁻ z, moment (gaussianGraphLaw G 7 2)
    (kernel (RegionCut G ({v} ∪ S)) (port (merge (registered T e) H))
      (scaleAt 7 (powers G {v} T + (bonds G {v} S).card) * t) (effectWeight 0 h) U)
    (8 / 3) (attach (φ y) (family z)) ∂familyLaw I) ∂μ

theorem point_drop (hd : Disjoint ({v} : Finset V) S)
    (T : Finset V) (e : I ↪ Rim G {v}) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (hH : ∀ m p, plug (R := {v}) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    pointLaunch T e H t h U μ g φ ≤ pointBill S T e h U * pendingMoment H t h U μ g φ := by
  exact pass_unmarked hd (registered T e) H _ t _ U hg hm hφ family_measurable
    (by norm_num : (1 : ℝ) ≤ 8 / 3) hH

theorem point_send (hd : Disjoint ({v} : Finset V) S)
    (T : Finset V) (e : I ↪ Rim G {v}) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (a : Seam G {v} S) (hv : v ∈ U) (hw : h v = none) :
    pointLaunch T e H t h U μ g φ ≤ pointBill S T e h U *
      pendingMoment (deposit a H) t h U (μ.prod (law (Retained.Leg 7)))
        (fun z ↦ g z.1) (fun z ↦ attach (φ z.1) (link z.2)) := by
  let f := atPoint G v ⟨a.val, (regionJoiningEdge_boundary _ _ hd a).1⟩
  refine pass_white (a := a) (u := ⟨v, by simp⟩) hd (registered T e) H _ t _ U hg hm hφ
    family_measurable (by norm_num : (1 : ℝ) ≤ 8 / 3) f rfl hv ?_
  intro p
  simp [effectWeight,hw]

end PEPSProofs.ReadoutBorn.SevenBoundary

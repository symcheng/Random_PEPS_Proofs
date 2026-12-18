import PEPSProofs.CheckerboardSevenGraphPairPay

/-! Transfer a dimer and the weighted untouched input on the original cut. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenDimerCertificate (dimerBlock)
open SevenGiftCertificate.TracedDimer

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y : V} {I : Type*} [Fintype I] [DecidableEq I] {i j : Fin 3}
  {M P Q : Type*} [Fintype M] [Fintype P] [Fintype Q]
  {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℝ≥0∞} {φ : Y → Input P Q}

omit [DecidableEq I] in
theorem pair_input_measurable :
    Measurable (fun z : Draws I ↦ attach (family z) vacuum) := by
  unfold attach
  apply (PiLp.continuous_toLp 2 (fun _ : (Unit × LabelsOf I 7) × Unit × LabelsOf I 2 ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  exact measurable_const.mul ((PiLp.continuous_apply 2
    (fun _ : LabelsOf I 7 × LabelsOf I 2 ↦ ℂ) (t.1.2,t.2.2)).measurable.comp family_measurable)

set_option synthInstance.maxSize 512 in
def dimerLaunch (T : Finset V) (y : V) (e : I ↪ Rim G {x}) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U : Finset V) (μ : Measure Y)
    (g : Y → ℝ≥0∞) (φ : Y → Input P Q) :=
  ∫⁻ p, g p * (∫⁻ z, moment (gaussianGraphLaw G 7 2)
    (kernel (RegionCut G (({y} ∪ {x}) ∪ S)) (port (merge (merge (start {y} T) (registered T e)) H))
      (scaleAt 7 (powers G ({y} ∪ {x}) T + (bonds G ({y} ∪ {x}) S).card) * t)
      (effectWeight 0 h) U)
    (8 / 3) (attach (φ p) (attach (family z) vacuum)) ∂familyLaw I) ∂μ

set_option synthInstance.maxSize 512 in
theorem dimer_drop (hd : Disjoint ({y} ∪ {x}) S) (T : Finset V) (e : I ↪ Rim G {x})
    (H : M → P → Rim G S → Fin 7) (t : ℂ) (h : V → Option (Fin 2)) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (hH : ∀ m p, plug (R := {y} ∪ {x}) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    dimerLaunch T y e H t h U μ g φ ≤ pairBill S T y e h U * pendingMoment H t h U μ g φ := by
  exact pass_unmarked hd (merge (start {y} T) (registered T e)) H _ t _ U hg hm hφ
    pair_input_measurable (by norm_num : (1 : ℝ) ≤ 8 / 3) hH

set_option synthInstance.maxSize 512 in
theorem dimer_send (hd : Disjoint ({y} ∪ {x}) S) (T : Finset V) (e : I ↪ Rim G {x})
    (H : M → P → Rim G S → Fin 7) (t : ℂ) (h : V → Option (Fin 2)) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (a : Seam G ({y} ∪ {x}) S) (u : IncidentEdge G y) (hu : u.val = a.val)
    (hy : y ∈ U) (hw : h y = none) :
    dimerLaunch T y e H t h U μ g φ ≤ pairBill S T y e h U *
      pendingMoment (deposit a H) t h U (μ.prod (law (SevenGiftCertificate.Retained.Leg 7)))
        (fun z ↦ g z.1) (fun z ↦ attach (φ z.1) (link z.2)) := by
  refine pass_white (a := a) (u := ⟨y,by simp⟩) hd (merge (start {y} T) (registered T e)) H _ t _ U
    hg hm hφ pair_input_measurable (by norm_num : (1 : ℝ) ≤ 8 / 3) u hu hy ?_
  intro p
  simp [effectWeight,hw]

end PEPSProofs.ReadoutBorn.SevenBoundary

import PEPSProofs.CheckerboardSevenGraphPairPass

/-! Simultaneous bounds on both readouts for a dimer move, including transfers into the seed. -/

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
  {e : I ↪ Rim G {x}}

theorem dimer_charge (hp : PairProfile T S y e i j)
    (h : V → Option (Fin 2)) (A W : Finset V) (hyA : y ∈ A) (hxA : x ∈ A) (hyW : y ∈ W) (hxW : x ∈ W)
    (hw : h y = none) (hg : MixedGifts)
    {m n p q : ℝ≥0∞} (hm : m ≤ pairBill S T y e h A * p)
    (hn : n ≤ pairBill S T y e (fun _ ↦ none) W * q) :
    m * n ≤ pairRate (dimerBlock i j) (Fintype.card I) * (p * q) := by
  refine (mul_le_mul' hm hn).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (pair_bill_bound hp h A W hyA hxA hyW hxW hw
    (mixed_of_gifts hg _ hp.capacity)) le_rfl

theorem dimer_drop_step (hp : PairProfile T S y e i j) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (A W : Finset V) (hyA : y ∈ A) (hxA : x ∈ A) (hyW : y ∈ W) (hxW : x ∈ W)
    (hw : h y = none) (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (hH : ∀ m p, plug (R := {y} ∪ {x}) (S := S) (fun _ ↦ 0) (H m p) = H m p) (hc : MixedGifts) :
    dimerLaunch T y e H t h A μ g φ * dimerLaunch T y e H t (fun _ ↦ none) W μ g φ ≤
      pairRate (dimerBlock i j) (Fintype.card I) * restPair H t h A W μ g φ := by
  have hd := Finset.disjoint_union_left.mpr ⟨hp.white_away, hp.black_away⟩
  exact dimer_charge hp h A W hyA hxA hyW hxW hw hc
    (dimer_drop hd T e H t h A hg hm hφ hH)
    (dimer_drop hd T e H t _ W hg hm hφ hH)

theorem dimer_send_step (hp : PairProfile T S y e i j) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (A W : Finset V) (hyA : y ∈ A) (hxA : x ∈ A) (hyW : y ∈ W) (hxW : x ∈ W)
    (hw : h y = none) (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (a : Seam G ({y} ∪ {x}) S) (u : IncidentEdge G y) (hu : u.val = a.val) (hc : MixedGifts) :
    dimerLaunch T y e H t h A μ g φ * dimerLaunch T y e H t (fun _ ↦ none) W μ g φ ≤
      pairRate (dimerBlock i j) (Fintype.card I) *
      restPair (deposit a H) t h A W (μ.prod (law (SevenGiftCertificate.Retained.Leg 7)))
        (fun z ↦ g z.1) (fun z ↦ attach (φ z.1) (link z.2)) := by
  have hd := Finset.disjoint_union_left.mpr ⟨hp.white_away, hp.black_away⟩
  exact dimer_charge hp h A W hyA hxA hyW hxW hw hc
    (dimer_send hd T e H t h A hg hm hφ a u hu hyA hw)
    (dimer_send hd T e H t _ W hg hm hφ a u hu hyW rfl)

end PEPSProofs.ReadoutBorn.SevenBoundary

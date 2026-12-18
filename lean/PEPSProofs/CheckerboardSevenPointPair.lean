import PEPSProofs.CheckerboardSevenPointStep

/-! The two readouts follow one move with the same law of the remaining inputs. -/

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

def restPair (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U W : Finset V) (μ : Measure Y)
    (g : Y → ℝ≥0∞) (φ : Y → Input P Q) :=
  pendingMoment H t h U μ g φ * pendingMoment H t (fun _ ↦ none) W μ g φ

def frontPair (T : Finset V) (e : I ↪ Rim G {v}) (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U W : Finset V) (μ : Measure Y)
    (g : Y → ℝ≥0∞) (φ : Y → Input P Q) :=
  pointLaunch T e H t h U μ g φ * pointLaunch T e H t (fun _ ↦ none) W μ g φ

def pairRate (b : CheckerboardSevenBlock) (k : ℕ) :=
  ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ) * ENNReal.ofReal (tracedTarget b k : ℝ)

theorem point_pair (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (h : V → Option (Fin 2)) (U W : Finset V) (hq : h v = none ∨ b.blackCount = 1)
    {m n r s : ℝ≥0∞} (h₁ : m ≤ pointBill S T e h U * r)
    (h₂ : n ≤ pointBill S T e (fun _ ↦ none) W * s) :
    m * n ≤ pairRate b (Fintype.card I) * (r * s) := by
  refine (mul_le_mul' h₁ h₂).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (mul_le_mul' (point_mixed hr hs hd e he hb hi hk h U hq)
    (point_traced hr hs hd e he hb hi hk W)) le_rfl

theorem drop_pair (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U W : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (hq : h v = none ∨ b.blackCount = 1)
    (hH : ∀ m p, plug (R := {v}) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    frontPair T e H t h U W μ g φ ≤ pairRate b (Fintype.card I) * restPair H t h U W μ g φ := by
  exact point_pair hr hs hd e he hb hi hk h U W hq
    (point_drop hd T e H t h U hg hm hφ hH) (point_drop hd T e H t _ W hg hm hφ hH)

theorem send_pair (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    (e : I ↪ Rim G {v}) (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (H : M → P → Rim G S → Fin 7) (t : ℂ)
    (h : V → Option (Fin 2)) (U W : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (a : Seam G {v} S) (hu : v ∈ U) (hw : v ∈ W) (hq : h v = none) :
    frontPair T e H t h U W μ g φ ≤ pairRate b (Fintype.card I) *
      restPair (deposit a H) t h U W (μ.prod (law (Retained.Leg 7)))
        (fun z ↦ g z.1) (fun z ↦ attach (φ z.1) (link z.2)) := by
  exact point_pair hr hs hd e he hb hi hk h U W (.inl hq)
    (point_send hd T e H t h U hg hm hφ a hu hq)
    (point_send hd T e H t _ W hg hm hφ a hw rfl)

end PEPSProofs.ReadoutBorn.SevenBoundary

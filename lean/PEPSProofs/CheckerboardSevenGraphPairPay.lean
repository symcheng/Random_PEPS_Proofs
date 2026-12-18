import PEPSProofs.CheckerboardSevenGraphPairBlock
import PEPSProofs.CheckerboardSevenGraphPairPrice
import PEPSProofs.CheckerboardSevenPointPair

/-! Charge the actual two-site launch at the profile dictated by the two support degrees. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.TracedDimer CheckerboardSeven
open SevenDimerCertificate (dimerBlock)

variable {i j : Fin 3}
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M : Type*} [Fintype B] [Fintype J] [Fintype K] [Fintype M]
  {I : Type*} [Fintype I] [DecidableEq I]

set_option synthInstance.maxSize 512 in
def pairBill (S T : Finset V) (y : V) (e : I ↪ Rim G {x})
    (h : V → Option (Fin 2)) (A : Finset V) :=
  ∫⁻ z, blockCost ({y} ∪ {x}) S (merge (start {y} T) (registered T e))
      (scaleAt 7 (powers G ({y} ∪ {x}) T + (bonds G ({y} ∪ {x}) S).card))
      (effectWeight 0 h) A (8 / 3) (attach (family z) vacuum) ∂familyLaw I

structure PairProfile (T S : Finset V) (y : V) (e : I ↪ Rim G {x}) (i j : Fin 3) : Prop where
  white_closed : Disjoint ({y} : Finset V) T
  black_closed : Disjoint ({x} : Finset V) T
  separated : Disjoint S T
  white_away : Disjoint ({y} : Finset V) S
  black_away : Disjoint ({x} : Finset V) S
  adjacent : G.Adj y x
  incoming : ∀ k, (e k).val ∉ bonds G {x} ({y} ∪ (S ∪ T))
  black_degree : supportDegree G (S ∪ T) x = i.val + 1
  white_degree : supportDegree G (S ∪ T) y = j.val + 1
  capacity : Fintype.card I ≤ (dimerBlock i j).capacity

variable {e : I ↪ Rim G {x}}

set_option synthInstance.maxSize 512 in
theorem pair_bill_exact (hp : PairProfile T S y e i j)
    (h : V → Option (Fin 2)) (A : Finset V) (hyA : y ∈ A) (hxA : x ∈ A)
    (hw : h y = none) :
    pairBill S T y e h A =
      dimerMoment (rowCount (h x) * 7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) (Fintype.card I) := by
  obtain ⟨hy,hx,hs,hys,hxs,ha,he,hi,hj,hk⟩ := hp
  unfold pairBill
  simp_rw [graph_pair_cost hy hx hs hys hxs ha e he h A hyA hxA, hi, hj, hw]
  exact count_arrays I (pair_capacity hk)
    (Nat.mul_pos (rows_pos _) (by positivity)) (Nat.mul_pos (rows_pos _) (by positivity))

theorem pair_bill_mixed (hp : PairProfile T S y e i j)
    (h : V → Option (Fin 2)) (A : Finset V) (hyA : y ∈ A) (hxA : x ∈ A)
    (hw : h y = none) :
    pairBill S T y e h A ≤ nativeMixed (dimerBlock i j) (Fintype.card I) := by
  rw [pair_bill_exact hp h A hyA hxA hw]
  exact pair_mixed_rows hp.capacity _

theorem pair_bill_trace (hp : PairProfile T S y e i j)
    (W : Finset V) (hyW : y ∈ W) (hxW : x ∈ W) :
    pairBill S T y e (fun _ ↦ none) W = nativeTrace (dimerBlock i j) (Fintype.card I) := by
  rw [pair_bill_exact hp _ W hyW hxW rfl]
  exact pair_trace_rows i j _

theorem pair_bill_bound (hp : PairProfile T S y e i j)
    (h : V → Option (Fin 2)) (A W : Finset V) (hyA : y ∈ A) (hxA : x ∈ A) (hyW : y ∈ W) (hxW : x ∈ W)
    (hw : h y = none) (hc : nativeMixed (dimerBlock i j) (Fintype.card I) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) (Fintype.card I) : ℝ)) :
    pairBill S T y e h A * pairBill S T y e (fun _ ↦ none) W ≤
      pairRate (dimerBlock i j) (Fintype.card I) := by
  rw [pair_bill_trace hp W hyW hxW]
  exact mul_le_mul' ((pair_bill_mixed hp h A hyA hxA hw).trans hc) (native_bound _ hp.capacity)

theorem pair_bill_joint (hp : PairProfile T S y e i j)
    (h : V → Option (Fin 2)) (A W : Finset V) (hyA : y ∈ A) (hxA : x ∈ A) (hyW : y ∈ W) (hxW : x ∈ W)
    (hw : h y = none) (hg : MixedGifts) :
    pairBill S T y e h A ^ (3 / 8 : ℝ) * pairBill S T y e (fun _ ↦ none) W ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (operationCharge (dimerBlock i j) (Fintype.card I) : ℝ)) := by
  rw [pair_bill_trace hp W hyW hxW]
  exact paired_native _ hp.capacity ((pair_bill_mixed hp h A hyA hxA hw).trans
    (mixed_of_gifts hg _ hp.capacity))

end PEPSProofs.ReadoutBorn.SevenBoundary

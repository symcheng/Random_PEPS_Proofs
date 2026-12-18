import PEPSProofs.CheckerboardSevenBondReport
import PEPSProofs.CheckerboardSevenBondSpin
import PEPSProofs.ReadoutWickRootSpins
import PEPSProofs.ReadoutWickEight

/-! Resolve the active centered pairs at fixed bond labels. Only the first
slot is allowed at an occupied non-root vertex outside the comparison region. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open MeasureTheory
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

def pairEval (m : Finset (Fin 2)) (a b c d : ℂ) :=
  (if 0 ∈ m then a - b else b) * (if 1 ∈ m then c - d else d)

theorem nonempty_eval (a b c d : ℂ) :
    ∑ m ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))), pairEval m a b c d =
      a * c - b * d := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [pairEval]
  ring

omit [Fintype V] in
theorem pairEval_sum (B S : Finset V) (r v : V) (a b c d : ℂ) :
    (∑ m ∈ wickPairMasks B S r v, pairEval m a b c d) =
      if v = r then a * c - b * d
      else if v ∈ S then a * (if v ∈ B then c else d) - b * d else b * d := by
  by_cases hr : v = r
  · rw [wickPairMasks, ite_eq_left hr, ite_eq_left hr]
    exact nonempty_eval _ _ _ _
  by_cases hv : v ∈ S
  · by_cases hb : v ∈ B
    · simp only [wickPairMasks, hr, hv, hb, ite_false, ite_true]
      exact nonempty_eval _ _ _ _
    · simp [wickPairMasks, hr, hv, hb, pairEval, sub_mul]
  simp [wickPairMasks, hr, hv, pairEval]

def packPair {K : ℕ} (l : ReplicaLabels G K) (e : Edge G) (j : Fin 2) : Fin K :=
  if j = 0 then (l e).1 else (l e).2

theorem slot_eval (w : V → Fin 2 → ℝ) (v : V) (hw : ∑ s, w v s = 1)
    (i : SiteIndex G (D ^ 2) v) (b : Prop) [Decidable b] (z : gaussianGraphSamples G D 2) :
    slot (w v) b v i (z v) =
      if b then coefficients (weightedGram (gaussianGraphRows z) w) v i - unitCoeff v i
      else unitCoeff v i := by
  split
  · exact slot_active w (by assumption) v hw i z
  exact slot_inactive _ (by assumption) _ _ _

def projected (w : V → Fin 2 → Fin 2 → ℝ) (A : SiteRows G D 2) (j : Fin 2) :=
  coefficients (weightedGram A (fun u ↦ w u j))

theorem packed_slots (w : V → Fin 2 → Fin 2 → ℝ) (v : V)
    (hw : ∀ j, ∑ s, w v j s = 1) (m : Finset (Fin 2)) (l : ReplicaLabels G (D ^ 2))
    (z : gaussianGraphSamples G D 2) :
    let i := replicaAtSite v l
    let P := projected w (gaussianGraphRows z)
    slotProduct (w v) m v (fun j ↦ atSite v (fun e ↦ packPair l e j)) (z v) =
      pairEval m (P 0 v i.1) (unitCoeff v i.1) (P 1 v i.2) (unitCoeff v i.2) := by
  intro i P
  simp only [slotProduct, Fin.prod_univ_two, packPair, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  rw [slot_eval (fun u ↦ w u 0) v (hw 0) _ _ z, slot_eval (fun u ↦ w u 1) v (hw 1) _ _ z]
  rfl

abbrev Masks (B S : Finset V) (r : V) := (v : V) → ↥(wickPairMasks B S r v)

def localPairSum (w : V → Fin 2 → Fin 2 → ℝ) (A : SiteRows G D 2)
    (B S : Finset V) (r v : V) (i : ReplicaIndex G (D ^ 2) v) :=
  ∑ m ∈ wickPairMasks B S r v,
    pairEval m (projected w A 0 v i.1) (unitCoeff v i.1) (projected w A 1 v i.2) (unitCoeff v i.2)

theorem product_pairSum (w : V → Fin 2 → Fin 2 → ℝ) (hw : ∀ v j, ∑ s, w v j s = 1)
    (B S : Finset V) (r : V) (l : ReplicaLabels G (D ^ 2)) (z : gaussianGraphSamples G D 2) :
    ∏ v, localPairSum w (gaussianGraphRows z) B S r v (replicaAtSite v l) =
      ∑ m : Masks B S r, fixedNetwork w (fun v ↦ (m v).val) (packPair l) z := by
  unfold localPairSum fixedNetwork
  conv_lhs =>
    arg 2
    ext v
    rw [← Finset.sum_coe_sort (wickPairMasks B S r v)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  exact (packed_slots w v (hw v) (m v).val l z).symm

theorem root_projected (A : SiteRows G D 2) (h : V → Option (Fin 2)) (r v : V)
    (a k j : Fin 2) :
    projected (wickRootWeights 0 h r a k) A j v =
      if v = r ∧ j = k then report A a v else readout A h v := by
  split
  · rename_i hv
    apply coefficients_congr
    simp only [weightedGram, wickRootWeights, ite_eq_left hv]
  · rename_i hv
    apply coefficients_congr
    simp only [weightedGram, wickRootWeights, ite_eq_right hv]

theorem pairSum_off (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (B S : Finset V) (r v : V) (a k : Fin 2) (hv : v ≠ r) (i : ReplicaIndex G (D ^ 2) v) :
    localPairSum (wickRootWeights 0 h r a k) A B S r v i =
      factor (readout A h) (report A a) B S r v i := by
  simp only [localPairSum, pairEval_sum, factor, root_projected, hv, false_and, ite_false]

theorem pairSum_root (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a : Fin 2) (i : ReplicaIndex G (D ^ 2) r) :
    localPairSum (wickRootWeights 0 h r a 0) A B S r r i -
      localPairSum (wickRootWeights 0 h r a 1) A B S r r i =
      factor (readout A h) (report A a) B S r r i := by
  simp only [localPairSum, pairEval_sum, factor, root_projected, true_and, ite_true,
    Fin.isValue, Fin.reduceEq, ite_false, sub_sub_sub_cancel_right]

theorem weight_orientations (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a : Fin 2) (l : ReplicaLabels G (D ^ 2)) :
    let P := fun k v ↦ localPairSum (wickRootWeights 0 h r a k) A B S r v (replicaAtSite v l)
    weight (readout A h) (report A a) B S r l = (∏ v, P 0 v) - ∏ v, P 1 v := by
  intro P
  let f := fun v ↦ factor (readout A h) (report A a) B S r v (replicaAtSite v l)
  have off (k : Fin 2) : ∏ v ∈ Finset.univ.erase r, P k v = ∏ v ∈ Finset.univ.erase r, f v :=
    Finset.prod_congr rfl fun v hv ↦ pairSum_off A h B S r v a k (Finset.mem_erase.mp hv).1 _
  change ∏ v, f v = _
  have hr := Finset.mem_univ r
  rw [← Finset.mul_prod_erase _ f hr, ← Finset.mul_prod_erase _ (P 0) hr,
    ← Finset.mul_prod_erase _ (P 1) hr, off, off, ← sub_mul]
  exact congrArg (· * _) (pairSum_root A h B S r a (replicaAtSite r l)).symm

def oriented (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (a k : Fin 2)
    (l : ReplicaLabels G (D ^ 2)) (z : gaussianGraphSamples G D 2) :=
  ∑ m : Masks B S r, fixedNetwork (wickRootWeights 0 h r a k)
    (fun v ↦ (m v).val) (packPair l) z

theorem weight_masks (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (a : Fin 2)
    (l : ReplicaLabels G (D ^ 2)) (z : gaussianGraphSamples G D 2) :
    weight (readout (gaussianGraphRows z) h) (report (gaussianGraphRows z) a) B S r l =
      oriented h B S r a 0 l z - oriented h B S r a 1 l z := by
  rw [weight_orientations]
  exact congrArg₂ (· - ·)
    (product_pairSum _ (fun v j ↦ sum_wickRootWeights 0 h r v a 0 j) B S r l z)
    (product_pairSum _ (fun v j ↦ sum_wickRootWeights 0 h r v a 1 j) B S r l z)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

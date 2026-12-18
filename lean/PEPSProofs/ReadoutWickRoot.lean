import PEPSProofs.ReadoutDeletionSupport
import PEPSProofs.ReadoutWickNative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Expand the sharp readout activity into the centered matrices on its actual support. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def nonemptyPairMasks : Finset (Finset (Fin 2)) := {{0}, {1}, Finset.univ}

/-- Inside the ball, an occupied vertex can use either copy or both. Outside
the ball only the first copy is allowed. At the root both copies are present
before expansion, and the empty mask cancels between the two orientations. -/
def wickPairMasks (B S : Finset V) (v x : V) : Finset (Finset (Fin 2)) :=
  if x = v then nonemptyPairMasks
  else if x ∈ S then if x ∈ B then nonemptyPairMasks else {{0}} else {∅}

omit [Fintype V] in
theorem wickPairMask_nonempty {B S : Finset V} {v x : V} {m : Finset (Fin 2)}
    (hx : x ∈ S) (hm : m ∈ wickPairMasks B S v x) : m.Nonempty := by
  by_cases hv : x = v
  · simp [wickPairMasks, hv, nonemptyPairMasks] at hm
    rcases hm with hm | hm | hm <;> simp [hm]
  · by_cases hb : x ∈ B
    · simp [wickPairMasks, hv, hx, hb, nonemptyPairMasks] at hm
      rcases hm with hm | hm | hm <;> simp [hm]
    · have he : m = {0} := by simpa [wickPairMasks, hv, hx, hb] using hm
      simp [he]

/-- Native two-copy tensor with the selected centered factors. -/
def replicaMaskTensor {I : Type*} [DecidableEq I] (m : Finset (Fin 2)) (X Y : Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  replicaTensor (if 0 ∈ m then X - 1 else 1) (if 1 ∈ m then Y - 1 else 1)

private theorem sum_nonemptyPairMasks {I : Type*} [DecidableEq I] (X Y : Matrix I I ℂ) :
    (∑ m ∈ nonemptyPairMasks, replicaMaskTensor m X Y) = replicaTensor X Y - 1 := by
  have left : ({0} : Finset (Fin 2)) ∉ ({ {1}, Finset.univ } : Finset (Finset (Fin 2))) := by decide
  have right : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by decide
  rw [nonemptyPairMasks, Finset.sum_insert left, Finset.sum_insert right, Finset.sum_singleton]
  ext i j
  have hI : (1 : Matrix (I × I) (I × I) ℂ) i j =
      (1 : Matrix I I ℂ) i.1 j.1 * (1 : Matrix I I ℂ) i.2 j.2 := by
    rw [← replicaTensor_one (ι := I)]
    rfl
  simp only [replicaMaskTensor, Finset.mem_singleton, Finset.mem_univ, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, replicaTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  rw [hI]
  ring

private theorem replicaMaskTensor_first {I : Type*} [DecidableEq I] (X Y : Matrix I I ℂ) :
    replicaMaskTensor {0} X Y = replicaTensor X 1 - 1 := by
  ext i j
  have hI : (1 : Matrix (I × I) (I × I) ℂ) i j =
      (1 : Matrix I I ℂ) i.1 j.1 * (1 : Matrix I I ℂ) i.2 j.2 := by
    rw [← replicaTensor_one (ι := I)]
    rfl
  simp only [replicaMaskTensor, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    replicaTensor, Matrix.of_apply, Matrix.sub_apply]
  rw [hI]
  ring

/-- The primitive root expansion preserves the support constraints pointwise. -/
theorem wickPairMasks_site (M : SiteOperators G D) (B S : Finset V) (v x : V)
    (X Y : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    (∑ m ∈ wickPairMasks B S v x,
      replicaMaskTensor m (Function.update M v X x) (Function.update M v Y x)) =
      Function.update (fun y ↦ if y ∈ S.erase v then
          replicaTensor (M y) (if y ∈ B then M y else 1) - 1 else 1)
        v (replicaTensor X Y - 1) x := by
  by_cases hx : x = v
  · subst x
    simpa [wickPairMasks] using sum_nonemptyPairMasks X Y
  · have herase : x ∈ S.erase v ↔ x ∈ S := Finset.mem_erase.trans (and_iff_right hx)
    simp only [wickPairMasks, hx, ite_false, Function.update_of_ne hx, herase]
    by_cases hs : x ∈ S
    · by_cases hb : x ∈ B
      · simpa [hs, hb] using sum_nonemptyPairMasks (M x) (M x)
      · simpa [hs, hb] using replicaMaskTensor_first (M x) (M x)
    · simp [hs, replicaMaskTensor, replicaTensor_one]

private theorem normalizedReplicaContraction_sum_sites {κ : V → Type*} [∀ x, Fintype (κ x)]
    (A : (x : V) → κ x → Matrix (ReplicaIndex G D x) (ReplicaIndex G D x) ℂ) :
    normalizedReplicaContraction (fun x ↦ ∑ k, A x k) =
      ∑ μ : (x : V) → κ x, normalizedReplicaContraction (fun x ↦ A x (μ x)) := by
  classical
  unfold normalizedReplicaContraction replicaContraction
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Matrix.sum_apply, Fintype.prod_sum]
  calc
    _ = ∑ x : ReplicaLabels G D, ∑ μ : (v : V) → κ v, ∑ y : ReplicaLabels G D,
        ∏ v, A v (μ v) (replicaAtSite v x) (replicaAtSite v y) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The sharp root uses the measured physical row in the selected copy. -/
def wickRootWeights (q : ℝ) (h : V → Option (Fin 2)) (v : V) (a k : Fin 2) :
    V → Fin 2 → Fin 2 → ℝ := fun x j ↦
  if x = v ∧ j = k then flipWeight 0 a else effectWeight q h x

omit [Fintype V] in
theorem sum_wickRootWeights (q : ℝ) (h : V → Option (Fin 2)) (v x : V) (a k j : Fin 2) :
    ∑ s, wickRootWeights q h v a k x j s = 1 := by
  unfold wickRootWeights
  split_ifs
  · fin_cases a <;> simp [flipWeight]
  · exact sum_effectWeight q h x

/-- One summand of a sharp root expansion, with a fixed mask at every vertex. -/
def wickPairSector (w : V → Fin 2 → Fin 2 → ℝ) (m : V → Finset (Fin 2))
    (x : gaussianGraphSamples G D 2) : ℂ :=
  normalizedReplicaContraction fun v ↦ replicaTensor (wickReplicaOperators w m x 0 v)
    (wickReplicaOperators w m x 1 v)

theorem wickPairSector_eq_product (w : V → Fin 2 → Fin 2 → ℝ) (m : V → Finset (Fin 2))
    (x : gaussianGraphSamples G D 2) :
    wickPairSector w m x = (doubleContraction (wickReplicaOperators w m x 0) /
        (D : ℂ) ^ Fintype.card (Edge G)) *
      (doubleContraction (wickReplicaOperators w m x 1) / (D : ℂ) ^ Fintype.card (Edge G)) :=
  normalizedReplicaContraction_tensor _ _

private theorem replicaMaskTensor_wickRootWeights (x : gaussianGraphSamples G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (v : V) (a k : Fin 2) (m : V → Finset (Fin 2)) (y : V) :
    let M := weightedGram (gaussianGraphRows x) (effectWeight q h)
    let K := weightedGram (gaussianGraphRows x) (fun _ ↦ flipWeight 0 a) v
    replicaMaskTensor (m y) (Function.update M v (if k = 0 then K else M v) y)
      (Function.update M v (if k = 1 then K else M v) y) =
    replicaTensor (wickReplicaOperators (wickRootWeights q h v a k) m x 0 y)
      (wickReplicaOperators (wickRootWeights q h v a k) m x 1 y) := by
  classical
  by_cases hy : y = v
  · subst y
    fin_cases k <;> simp [wickRootWeights, weightedGram, replicaMaskTensor, wickReplicaOperators]
  · simp [wickRootWeights, weightedGram, replicaMaskTensor, wickReplicaOperators, hy]

private theorem wickOrientedRoot_eq_sum (x : gaussianGraphSamples G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a k : Fin 2) :
    let M := weightedGram (gaussianGraphRows x) (effectWeight q h)
    let K := weightedGram (gaussianGraphRows x) (fun _ ↦ flipWeight 0 a) v
    normalizedReplicaContraction (Function.update (fun y ↦ if y ∈ S.erase v then
      replicaTensor (M y) (if y ∈ B then M y else 1) - 1 else 1) v
      (replicaTensor (if k = 0 then K else M v) (if k = 1 then K else M v) - 1)) =
    ∑ μ : (y : V) → ↥(wickPairMasks B S v y),
      wickPairSector (wickRootWeights q h v a k) (fun y ↦ (μ y).val) x := by
  classical
  intro M K
  let F (y : V) (m : ↥(wickPairMasks B S v y)) := replicaMaskTensor m.val
    (Function.update M v (if k = 0 then K else M v) y)
    (Function.update M v (if k = 1 then K else M v) y)
  have hF (y : V) : (∑ m, F y m) = Function.update (fun y ↦ if y ∈ S.erase v then
      replicaTensor (M y) (if y ∈ B then M y else 1) - 1 else 1) v
      (replicaTensor (if k = 0 then K else M v) (if k = 1 then K else M v) - 1) y := by
    change (∑ m : ↥(wickPairMasks B S v y), replicaMaskTensor m.val
      (Function.update M v (if k = 0 then K else M v) y)
      (Function.update M v (if k = 1 then K else M v) y)) = _
    rw [Finset.sum_coe_sort (wickPairMasks B S v y) (fun m ↦ replicaMaskTensor m
      (Function.update M v (if k = 0 then K else M v) y)
      (Function.update M v (if k = 1 then K else M v) y))]
    exact wickPairMasks_site M B S v y _ _
  rw [← funext hF, normalizedReplicaContraction_sum_sites]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg normalizedReplicaContraction ?_
  exact funext fun y ↦ replicaMaskTensor_wickRootWeights x q h v a k (fun y ↦ (μ y).val) y

/-- The root term is the signed sum of both Wick orientations on the actual
comparison region and support. Each orientation uses the allowed nonempty masks. -/
theorem sharpRootActivity_eq_sum_wickPairSectors (x : gaussianGraphSamples G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a : Fin 2) :
    sharpRootActivity (gaussianGraphRows x) q h B S v a =
      ((∑ μ : (y : V) → ↥(wickPairMasks B S v y),
          wickPairSector (wickRootWeights q h v a 0) (fun y ↦ (μ y).val) x) -
        (∑ μ : (y : V) → ↥(wickPairMasks B S v y),
          wickPairSector (wickRootWeights q h v a 1) (fun y ↦ (μ y).val) x)).re := by
  classical
  have h₀ := wickOrientedRoot_eq_sum x q h B S v a 0
  have h₁ := wickOrientedRoot_eq_sum x q h B S v a 1
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] at h₀ h₁
  rw [← h₀, ← h₁]
  simp only [sharpRootActivity, replicaActivity, weightedOperators, Finset.mem_univ, ite_true,
    normalizedReplicaContraction]
  rw [← sub_div, ← replicaContraction_update_sub]
  congr 3
  abel_nf

/-- Concatenate the physical weights of two groups of replicas. -/
def wickJoinWeights {p t : ℕ} (w : V → Fin p → Fin 2 → ℝ) (w' : V → Fin t → Fin 2 → ℝ) :
    V → Fin (p + t) → Fin 2 → ℝ :=
  fun v ↦ Fin.append (w v) (w' v)

def wickJoinMasks {p t : ℕ} (m : V → Finset (Fin p)) (m' : V → Finset (Fin t)) :
    V → Finset (Fin (p + t)) := fun v ↦
  Finset.univ.filter fun j ↦ Fin.append (fun k ↦ decide (k ∈ m v)) (fun k ↦ decide (k ∈ m' v)) j

omit [Fintype V] [LinearOrder V] in
theorem sum_wickJoinWeights {p t : ℕ} {w : V → Fin p → Fin 2 → ℝ} {w' : V → Fin t → Fin 2 → ℝ}
    (hw : ∀ v j, ∑ s, w v j s = 1) (hw' : ∀ v j, ∑ s, w' v j s = 1) :
    ∀ v j, ∑ s, wickJoinWeights w w' v j s = 1 := by
  intro v j
  refine @Fin.addCases p t (fun j ↦ (∑ s, wickJoinWeights w w' v j s) = 1) ?_ ?_ j
  · intro i
    simpa only [wickJoinWeights, Fin.append_left] using hw v i
  · intro i
    simpa only [wickJoinWeights, Fin.append_right] using hw' v i

theorem wickReplicaOperators_join_first {p t : ℕ} (w : V → Fin p → Fin 2 → ℝ) (w' : V → Fin t → Fin 2 → ℝ)
    (m : V → Finset (Fin p)) (m' : V → Finset (Fin t)) (x : gaussianGraphSamples G D 2) (j : Fin p) :
    wickReplicaOperators (wickJoinWeights w w') (wickJoinMasks m m') x (Fin.castAdd t j) =
      wickReplicaOperators w m x j := by
  funext v
  simp [wickReplicaOperators, wickJoinWeights, wickJoinMasks]

theorem wickReplicaOperators_join_second {p t : ℕ} (w : V → Fin p → Fin 2 → ℝ) (w' : V → Fin t → Fin 2 → ℝ)
    (m : V → Finset (Fin p)) (m' : V → Finset (Fin t)) (x : gaussianGraphSamples G D 2) (j : Fin t) :
    wickReplicaOperators (wickJoinWeights w w') (wickJoinMasks m m') x (Fin.natAdd p j) =
      wickReplicaOperators w' m' x j := by
  funext v
  simp only [wickReplicaOperators, wickJoinWeights, wickJoinMasks, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.append_right, decide_eq_true_eq]

/-- Two arbitrary sectors give the four-copy product with their two masks
concatenated independently at each site. -/
theorem wickPairSector_mul_eq_four (w w' : V → Fin 2 → Fin 2 → ℝ) (m m' : V → Finset (Fin 2))
    (x : gaussianGraphSamples G D 2) :
    wickPairSector w m x * wickPairSector w' m' x =
      (∏ j, doubleContraction (wickReplicaOperators (wickJoinWeights w w') (wickJoinMasks m m') x j)) /
        ((D : ℂ) ^ 4) ^ Fintype.card (Edge G) := by
  rw [Fin.prod_univ_add (a := 2) (b := 2)]
  simp only [wickReplicaOperators_join_first, wickReplicaOperators_join_second, Fin.prod_univ_two,
    wickPairSector_eq_product]
  rw [show ((D : ℂ) ^ 4) ^ Fintype.card (Edge G) = ((D : ℂ) ^ Fintype.card (Edge G)) ^ 4 by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 4]]
  ring

theorem wickPairSector_mul_integrable (w w' : V → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (hw' : ∀ v j, ∑ s, w' v j s = 1)
    (m m' : V → Finset (Fin 2)) :
    Integrable (fun x ↦ wickPairSector w m x * wickPairSector w' m' x) (gaussianGraphLaw G D 2) := by
  simp_rw [wickPairSector_mul_eq_four, ← wickReplicaNetwork_eq_prod_native _ (sum_wickJoinWeights hw hw')]
  exact (wickReplicaNetwork_integrable _ _).div_const _

/-- The joint moment of any two oriented root sectors is a finite, normalized
four-copy spin sum on the original graph. -/
theorem wickPairSector_mul_integral (hD : 0 < D) (w w' : V → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (hw' : ∀ v j, ∑ s, w' v j s = 1)
    (m m' : V → Finset (Fin 2)) :
    (∫ x, wickPairSector w m x * wickPairSector w' m' x ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (wickJoinMasks m m' v),
        (∏ v, wickReplicaCoefficient (wickJoinWeights w w' v) (wickJoinMasks m m' v) (π v)) *
          ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
            (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) := by
  simp_rw [wickPairSector_mul_eq_four]
  exact wickMixedNativeFour_integral hD _ (sum_wickJoinWeights hw hw') _

private theorem conj_doubleContraction_of_conj_swap (M : SiteOperators G D)
    (h : ∀ v i j, conj (M v i j) = M v j i) : conj (doubleContraction M) = doubleContraction M := by
  unfold doubleContraction
  simp_rw [map_sum, map_prod, h]
  exact Finset.sum_comm

private theorem conj_wickReplicaOperator (w : V → Fin 2 → Fin 2 → ℝ) (m : V → Finset (Fin 2))
    (x : gaussianGraphSamples G D 2) (j : Fin 2) (v : V) (i k : SiteIndex G D v) :
    conj (wickReplicaOperators w m x j v i k) = wickReplicaOperators w m x j v k i := by
  have hG : conj (weightedGram (gaussianGraphRows x) (fun u ↦ w u j) v i k) =
      weightedGram (gaussianGraphRows x) (fun u ↦ w u j) v k i := by
    simp only [weightedGram, Matrix.of_apply, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg ((w v j s : ℂ) * ·) (mul_comm _ _)
  have hI : conj ((1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) i k) =
      (1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) k i := by
    by_cases h : i = k <;> simp [Matrix.one_apply, h, eq_comm]
  by_cases hj : j ∈ m v
  · simp only [wickReplicaOperators, hj, ite_true, Matrix.sub_apply, map_sub, hG, hI]
  · simp only [wickReplicaOperators, hj, ite_false, hI]

theorem wickPairSector_ofReal_re (w : V → Fin 2 → Fin 2 → ℝ) (m : V → Finset (Fin 2))
    (x : gaussianGraphSamples G D 2) :
    ((wickPairSector w m x).re : ℂ) = wickPairSector w m x := by
  apply Complex.conj_eq_iff_re.mp
  rw [wickPairSector_eq_product]
  simp only [map_mul, map_div₀, map_pow, map_natCast,
    conj_doubleContraction_of_conj_swap _ (conj_wickReplicaOperator w m x _)]

/-- Sum the mixed four-copy moments over both choices of the support masks. -/
def wickRootOrientationMoment (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (q : ℝ) (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a k l : Fin 2) : ℂ :=
  ∑ μ : (y : V) → ↥(wickPairMasks B S v y), ∑ ν : (y : V) → ↥(wickPairMasks B S v y),
    ∫ x, wickPairSector (wickRootWeights q h v a k) (fun y ↦ (μ y).val) x *
      wickPairSector (wickRootWeights q h v a l) (fun y ↦ (ν y).val) x ∂gaussianGraphLaw G D 2

set_option maxHeartbeats 1000000 in
private theorem sharpRootActivity_sq_integrable_and_integral (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    Integrable (fun x ↦ sharpRootActivity (gaussianGraphRows x) q h B S v a ^ 2)
      (gaussianGraphLaw G D 2) ∧
    (∫ x, sharpRootActivity (gaussianGraphRows x) q h B S v a ^ 2 ∂gaussianGraphLaw G D 2) =
      (wickRootOrientationMoment G D q h B S v a 0 0 - wickRootOrientationMoment G D q h B S v a 0 1 -
        wickRootOrientationMoment G D q h B S v a 1 0 + wickRootOrientationMoment G D q h B S v a 1 1).re := by
  classical
  let Masks := (y : V) → ↥(wickPairMasks B S v y)
  let f (k : Fin 2) (μ : Masks) (x : gaussianGraphSamples G D 2) :=
    wickPairSector (wickRootWeights q h v a k) (fun y ↦ (μ y).val) x
  let A (k : Fin 2) (x : gaussianGraphSamples G D 2) := ∑ μ, f k μ x
  have hi (k l : Fin 2) (μ ν : Masks) : Integrable (fun x ↦ f k μ x * f l ν x) (gaussianGraphLaw G D 2) :=
    wickPairSector_mul_integrable _ _ (fun y j ↦ sum_wickRootWeights q h v y a k j)
      (fun y j ↦ sum_wickRootWeights q h v y a l j) _ _
  have hmul (k l : Fin 2) (x : gaussianGraphSamples G D 2) :
      A k x * A l x = ∑ μ : Masks, ∑ ν : Masks, f k μ x * f l ν x := by
    unfold A
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.mul_sum _ _ _
  have hiSum (k l : Fin 2) (μ : Masks) :
      Integrable (fun x ↦ ∑ ν : Masks, f k μ x * f l ν x) (gaussianGraphLaw G D 2) :=
    integrable_finsetSum _ fun ν _ ↦ hi k l μ ν
  have hA (k l : Fin 2) : Integrable (fun x ↦ A k x * A l x) (gaussianGraphLaw G D 2) := by
    simp_rw [hmul]
    exact integrable_finsetSum _ fun μ _ ↦ hiSum k l μ
  have hM (k l : Fin 2) : (∫ x, A k x * A l x ∂gaussianGraphLaw G D 2) =
      wickRootOrientationMoment G D q h B S v a k l := by
    simp_rw [hmul]
    rw [integral_finsetSum _ (fun μ _ ↦ hiSum k l μ)]
    simp_rw [integral_finsetSum _ (fun ν _ ↦ hi k l _ ν)]
    rfl
  have hr (x : gaussianGraphSamples G D 2) (k : Fin 2) : ((A k x).re : ℂ) = A k x := by
    simp only [A, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ wickPairSector_ofReal_re _ _ _
  have hs (x : gaussianGraphSamples G D 2) :
      (↑(sharpRootActivity (gaussianGraphRows x) q h B S v a ^ 2) : ℂ) =
        A 0 x * A 0 x - A 0 x * A 1 x - A 1 x * A 0 x + A 1 x * A 1 x := by
    rw [sharpRootActivity_eq_sum_wickPairSectors, Complex.ofReal_pow]
    change ((↑((A 0 x - A 1 x).re) : ℂ) ^ 2) = _
    rw [Complex.sub_re, Complex.ofReal_sub, hr, hr]
    ring
  constructor
  · refine ((((hA 0 0).sub (hA 0 1)).sub (hA 1 0)).add (hA 1 1)).re.congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      change (A 0 x * A 0 x - A 0 x * A 1 x - A 1 x * A 0 x + A 1 x * A 1 x).re = _
      rw [← hs x, Complex.ofReal_re]
  · rw [← Complex.ofReal_re (∫ x, sharpRootActivity (gaussianGraphRows x) q h B S v a ^ 2
      ∂gaussianGraphLaw G D 2)]
    simp_rw [← integral_complex_ofReal, hs]
    have hadd := integral_add (((hA 0 0).sub (hA 0 1)).sub (hA 1 0)) (hA 1 1)
    have hsub := integral_sub ((hA 0 0).sub (hA 0 1)) (hA 1 0)
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_sub (hA 0 0) (hA 0 1)]
    simp only [hM]

/-- The sharp activity's second moment is the signed combination of its
four native joint moments. -/
theorem integral_sharpRootActivity_sq_eq_wick (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    (∫ x, sharpRootActivity (gaussianGraphRows x) q h B S v a ^ 2 ∂gaussianGraphLaw G D 2) =
      (wickRootOrientationMoment G D q h B S v a 0 0 - wickRootOrientationMoment G D q h B S v a 0 1 -
        wickRootOrientationMoment G D q h B S v a 1 0 + wickRootOrientationMoment G D q h B S v a 1 1).re :=
  (sharpRootActivity_sq_integrable_and_integral q h B S v a).2

/-- The Wick identity computes the exact nonnegative moment used by the
two-denominator bound for a resummed support contribution. -/
theorem lintegral_deletionSharpActivity_sq_eq_wick (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) =
      ENNReal.ofReal (wickRootOrientationMoment G D q h B S v a 0 0 -
        wickRootOrientationMoment G D q h B S v a 0 1 - wickRootOrientationMoment G D q h B S v a 1 0 +
        wickRootOrientationMoment G D q h B S v a 1 1).re := by
  have h := sharpRootActivity_sq_integrable_and_integral (G := G) (D := D) q h B S v a
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by
    unfold deletionSharpActivity
    rw [← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

end PEPSProofs.ReadoutBorn

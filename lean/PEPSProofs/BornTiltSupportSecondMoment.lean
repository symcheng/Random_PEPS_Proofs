import PEPSProofs.BornTiltSupportSite
import PEPSProofs.BornTiltConnected
import PEPSProofs.ReadoutWickRootSpins
import PEPSProofs.ReadoutWickEightPhysical
import PEPSProofs.ReadoutWickSupportBound

/-! Finite replica moments on the sharp-outcome graph, with the physical
row counts and the virtual edge dimensions kept separate. -/

open ManyBody (Edge)
open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The coefficient of the specified moved copies. -/
def bornSupportReplicaCoefficient (y : Option (Fin p)) (B : Finset J) (π : Equiv.Perm B) : ℝ :=
  if π.support = Finset.univ then ((bornSupportRowCount y : ℝ)⁻¹) ^ wickSpinLength π else 0

omit [Fintype J] in
theorem bornSupportReplicaCoefficient_nonneg (y : Option (Fin p)) (B : Finset J) (π : Equiv.Perm B) :
    0 ≤ bornSupportReplicaCoefficient y B π := by
  unfold bornSupportReplicaCoefficient
  split_ifs <;> positivity

private def bornSupportReplicaSite (y : Option (Fin p)) (B : Finset J) (v : V)
    (a b : J → SiteIndex G D v) (x : gaussianGraphSiteSample G D p v) : ℂ :=
  (∏ j ∈ Bᶜ, wickDelta (a j) (b j)) * ∏ j : B,
    bornSupportCenteredPair y (Fintype.equivFin _ (a j.val)) (Fintype.equivFin _ (b j.val)) x

private theorem bornSupportReplicaSite_integral (hp : p ≠ 0) (y : Option (Fin p))
    (B : Finset J) (v : V) (a b : J → SiteIndex G D v) :
    (∫ x, bornSupportReplicaSite y B v a b x ∂gaussianGraphSiteLaw G D p v) =
      ∑ π : Equiv.Perm B, (bornSupportReplicaCoefficient y B π : ℂ) *
        wickMatchingWeight a b (Equiv.Perm.ofSubtype π) := by
  classical
  unfold bornSupportReplicaSite gaussianGraphSiteLaw
  rw [integral_const_mul, bornSupportCenteredProduct_moment hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have he : wickMatchingWeight (fun j : B ↦ Fintype.equivFin _ (a j.val))
      (fun j : B ↦ Fintype.equivFin _ (b j.val)) π =
      wickMatchingWeight (fun j : B ↦ a j.val) (fun j : B ↦ b j.val) π := by
    simp [wickMatchingWeight_eq_ite]
  rw [he, wickMatchingWeight_ofSubtype]
  unfold bornSupportReplicaCoefficient
  split_ifs <;> push_cast <;> ring

private abbrev BornSupportLabels (G : SimpleGraph V) [DecidableRel G.Adj] (J : Type*) (D : ℕ) :=
  Edge G → J → Fin D

private def bornSupportReplicaNetwork (y : V → Option (Fin p)) (m : V → Finset J)
    (x : gaussianGraphSamples G D p) : ℂ :=
  ∑ a : BornSupportLabels G J D, ∑ b : BornSupportLabels G J D,
    ∏ v, bornSupportReplicaSite (y v) (m v) v (fun j ↦ atSite v (fun e ↦ a e j))
      (fun j ↦ atSite v (fun e ↦ b e j)) (x v)

private theorem bornSupportReplicaFixedLabels_integrable (y : V → Option (Fin p)) (m : V → Finset J)
    (a b : BornSupportLabels G J D) :
    Integrable (fun x : gaussianGraphSamples G D p ↦
      ∏ v, bornSupportReplicaSite (y v) (m v) v (fun j ↦ atSite v (fun e ↦ a e j))
        (fun j ↦ atSite v (fun e ↦ b e j)) (x v)) (gaussianGraphLaw G D p) := by
  unfold gaussianGraphLaw
  apply Integrable.fintype_prod_dep
  intro v
  unfold bornSupportReplicaSite gaussianGraphSiteLaw
  exact (bornSupportCenteredProduct_integrable _ _ _).const_mul _

private theorem bornSupportReplicaNetwork_integrable (y : V → Option (Fin p)) (m : V → Finset J) :
    Integrable (bornSupportReplicaNetwork (G := G) (D := D) y m) (gaussianGraphLaw G D p) := by
  unfold bornSupportReplicaNetwork
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    bornSupportReplicaFixedLabels_integrable y m a b

private theorem bornSupportReplicaNetwork_integral (hp : p ≠ 0)
    (y : V → Option (Fin p)) (m : V → Finset J) :
    (∫ x, bornSupportReplicaNetwork (G := G) (D := D) y m x ∂gaussianGraphLaw G D p) =
      ∑ π : (v : V) → Equiv.Perm (m v), (∏ v, (bornSupportReplicaCoefficient (y v) (m v) (π v) : ℂ)) *
        ∏ e : Edge G, wickBondWeightSum D (Equiv.Perm.ofSubtype (π e.val.1))
          (Equiv.Perm.ofSubtype (π e.val.2)) := by
  classical
  let c (π : (v : V) → Equiv.Perm (m v)) := ∏ v, (bornSupportReplicaCoefficient (y v) (m v) (π v) : ℂ)
  let f (a b : BornSupportLabels G J D) (π : (v : V) → Equiv.Perm (m v)) :=
    ∏ v, wickMatchingWeight (fun j ↦ atSite v (fun e ↦ a e j))
      (fun j ↦ atSite v (fun e ↦ b e j)) (Equiv.Perm.ofSubtype (π v))
  have integrable_sum (a : BornSupportLabels G J D) :=
    integrable_finsetSum Finset.univ (fun b _ ↦ bornSupportReplicaFixedLabels_integrable y m a b)
  unfold bornSupportReplicaNetwork
  rw [integral_finsetSum _ (fun a _ ↦ integrable_sum a)]
  simp_rw [integral_finsetSum _ (fun b _ ↦ bornSupportReplicaFixedLabels_integrable y m _ b)]
  simp_rw [gaussianGraphLaw, integral_fintype_prod_eq_prod, bornSupportReplicaSite_integral hp,
    Fintype.prod_sum, Finset.prod_mul_distrib]
  change (∑ a : BornSupportLabels G J D, ∑ b : BornSupportLabels G J D, ∑ π, c π * f a b π) = _
  calc
    _ = ∑ a : BornSupportLabels G J D, ∑ π, ∑ b : BornSupportLabels G J D, c π * f a b π :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ π, ∑ a : BornSupportLabels G J D, ∑ b : BornSupportLabels G J D, c π * f a b π :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ ↦ congrArg (c π * ·)
        (wickGraphVirtualSum_eq_prod_bonds (G := G) D (fun v ↦ Equiv.Perm.ofSubtype (π v)))

omit [Fintype J] [Fintype V] in
/-- One copy of the native operator with its centered factors prescribed
by a replica mask. -/
def bornSupportReplicaOperator (A : SiteRows G D p) (m : V → Finset J) (j : J) : SiteOperators G D :=
  fun v ↦ if j ∈ m v then activeGram A v - 1 else 1

/-- A normalized native contraction in one of the prescribed replicas. -/
def bornSupportReplicaContraction (A : SiteRows G D p) (m : V → Finset J) (j : J) : ℂ :=
  doubleContraction (bornSupportReplicaOperator A m j) / (D : ℂ) ^ Fintype.card (Edge G)

private theorem bornSupportReplicaSite_eq_prod (hp : p ≠ 0) (H : Finset V) (y : H → Fin p)
    (m : V → Finset J) (x : gaussianGraphSamples G D p) (v : V) (a b : J → SiteIndex G D v) :
    bornSupportReplicaSite (bornSupportOutcome H y v) (m v) v a b (x v) =
      ∏ j, bornSupportReplicaOperator (bornDefectRows (gaussianGraphRows x) H y) m j v (a j) (b j) := by
  classical
  let M (j : J) := bornSupportReplicaOperator (bornDefectRows (gaussianGraphRows x) H y) m j v (a j) (b j)
  unfold bornSupportReplicaSite
  have hIn : (∏ j : m v, bornSupportCenteredPair (bornSupportOutcome H y v)
      (Fintype.equivFin _ (a j.val)) (Fintype.equivFin _ (b j.val)) (x v)) = ∏ j ∈ m v, M j := by
    rw [← Finset.prod_coe_sort (m v) M]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bornSupportCenteredPair_eq_gram hp x H y v]
    simp only [M, bornSupportReplicaOperator, j.property, ite_true]
  have hOut : (∏ j ∈ (m v)ᶜ, wickDelta (a j) (b j)) = ∏ j ∈ (m v)ᶜ, M j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [M, bornSupportReplicaOperator, Finset.mem_compl.mp hj, wickDelta, Matrix.one_apply, eq_comm]
  change (∏ j ∈ (m v)ᶜ, wickDelta (a j) (b j)) * _ = ∏ j, M j
  rw [hIn, hOut, mul_comm, Finset.prod_mul_prod_compl]

private theorem bornSupport_sum_replica_labels {E A : Type*} [Fintype E] [DecidableEq E] [Fintype A]
    (f : J → (E → A) × (E → A) → ℂ) :
    (∑ a : E → J → A, ∑ b : E → J → A, ∏ j, f j ((fun k ↦ a k j), (fun k ↦ b k j))) =
      ∏ j, ∑ a : E → A, ∑ b : E → A, f j (a, b) := by
  classical
  let transposeLabels := Equiv.piComm (fun (_ : J) (_ : E) ↦ A)
  let e := (Equiv.arrowProdEquivProdArrow J (fun _ ↦ E → A) (fun _ ↦ E → A)).trans
    (Equiv.prodCongr transposeLabels transposeLabels)
  calc
    _ = ∑ ab : (E → J → A) × (E → J → A), ∏ j, f j (e.symm ab j) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ ab : J → (E → A) × (E → A), ∏ j, f j (ab j) := by
      simpa only [Equiv.symm_apply_apply] using (e.sum_comp (fun ab ↦ ∏ j, f j (e.symm ab j))).symm
    _ = _ := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_congr rfl fun j _ ↦ Fintype.sum_prod_type (f j)

private theorem bornSupportReplicaNetwork_eq_prod (hp : p ≠ 0) (H : Finset V) (y : H → Fin p)
    (m : V → Finset J) (x : gaussianGraphSamples G D p) :
    bornSupportReplicaNetwork (bornSupportOutcome H y) m x =
      ∏ j, doubleContraction (bornSupportReplicaOperator (bornDefectRows (gaussianGraphRows x) H y) m j) := by
  classical
  let M := bornSupportReplicaOperator (bornDefectRows (gaussianGraphRows x) H y) m
  let f (j : J) (ab : (Edge G → Fin D) × (Edge G → Fin D)) : ℂ :=
    ∏ v, M j v (atSite v ab.1) (atSite v ab.2)
  calc
    _ = ∑ a : Edge G → J → Fin D, ∑ b : Edge G → J → Fin D, ∏ j, f j ((fun k ↦ a k j), (fun k ↦ b k j)) := by
      unfold bornSupportReplicaNetwork
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [bornSupportReplicaSite_eq_prod hp H y]
      exact Finset.prod_comm
    _ = _ := bornSupport_sum_replica_labels f

private theorem bornSupportReplicaContract_prod_eq_normalized (A : SiteRows G D p) (m : V → Finset J) :
    (∏ j, bornSupportReplicaContraction A m j) =
      (∏ j, doubleContraction (bornSupportReplicaOperator A m j)) /
        ((D : ℂ) ^ Fintype.card J) ^ Fintype.card (Edge G) := by
  simp only [bornSupportReplicaContraction, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [Nat.mul_comm (Fintype.card (Edge G))]

/-- The replica product on sharp-outcome rows is integrable under the
original graph Gaussian law. -/
theorem bornSupportReplicaContractions_integrable (hp : p ≠ 0) (H : Finset V) (y : H → Fin p)
    (m : V → Finset J) :
    Integrable (fun x ↦ ∏ j, bornSupportReplicaContraction (bornDefectRows (gaussianGraphRows x) H y) m j)
      (gaussianGraphLaw G D p) := by
  simp_rw [bornSupportReplicaContract_prod_eq_normalized, ← bornSupportReplicaNetwork_eq_prod hp H y m]
  exact (bornSupportReplicaNetwork_integrable (bornSupportOutcome H y) m).div_const _

/-- The exact normalized spin sum of the prescribed replica masks. -/
def bornSupportSpinSum (D : ℕ) (y : V → Option (Fin p)) (m : V → Finset J) : ℝ :=
  ∑ π : (v : V) → Equiv.Perm (m v), (∏ v, bornSupportReplicaCoefficient (y v) (m v) (π v)) *
    ∏ e : Edge G, wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1)) (Equiv.Perm.ofSubtype (π e.val.2))

theorem bornSupportSpinSum_nonneg (y : V → Option (Fin p)) (m : V → Finset J) :
    0 ≤ bornSupportSpinSum (G := G) D y m := by
  refine Finset.sum_nonneg fun π _ ↦ mul_nonneg
    (Finset.prod_nonneg fun v _ ↦ bornSupportReplicaCoefficient_nonneg (y v) (m v) (π v)) ?_
  exact Finset.prod_nonneg fun _ _ ↦ wickSpinEdgeWeight_nonneg (Nat.cast_nonneg D) _ _

/-- Wick expansion for the actual graph Gaussian sample. At a measured
vertex the physical coefficient of a moved permutation is exactly one. -/
theorem bornSupportReplicaContractions_integral (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (m : V → Finset J) :
    (∫ x, ∏ j, bornSupportReplicaContraction (bornDefectRows (gaussianGraphRows x) H y) m j
      ∂gaussianGraphLaw G D p) = (bornSupportSpinSum (G := G) D (bornSupportOutcome H y) m : ℂ) := by
  classical
  simp_rw [bornSupportReplicaContract_prod_eq_normalized, ← bornSupportReplicaNetwork_eq_prod hp H y m]
  rw [integral_div, bornSupportReplicaNetwork_integral hp, Finset.sum_div]
  unfold bornSupportSpinSum
  push_cast
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [mul_div_assoc, ← wickGraphVirtualSum_eq_prod_bonds (G := G) D (fun v ↦ Equiv.Perm.ofSubtype (π v)),
    wickGraphVirtualSum_eq_prod_normalized_weights hD]

section TwoHoles

/-- Inside the support, each ordinary vertex is occupied in one or both
copies. Each hole is occupied in just its chosen copy. -/
def bornTwoHoleMasks (S : Finset V) (v w : V) (k : Fin 2) (x : V) : Finset (Finset (Fin 2)) :=
  if x = v then {{k}} else if x = w then {{0}} else wickPairMasks Finset.univ S v x

/-- The two native contractions for a fixed mask. -/
def bornTwoHoleSector (A : SiteRows G D p) (m : V → Finset (Fin 2)) : ℂ :=
  ∏ j, bornSupportReplicaContraction A m j

private theorem bornTwoHoleSector_eq_replica (A : SiteRows G D p) (m : V → Finset (Fin 2)) :
    bornTwoHoleSector A m = normalizedReplicaContraction
      (fun x ↦ replicaMaskTensor (m x) (activeGram A x) (activeGram A x)) := by
  rw [bornTwoHoleSector, Fin.prod_univ_two, bornSupportReplicaContraction, bornSupportReplicaContraction,
    ← normalizedReplicaContraction_tensor]
  rfl

/-- A fixed orientation at the first hole, with the second hole in copy zero. -/
def bornTwoHoleOrientation (A : SiteRows G D p) (S : Finset V) (v w : V) (k : Fin 2) : ℂ :=
  ∑ m : (x : V) → ↥(bornTwoHoleMasks S v w k x), bornTwoHoleSector A (fun x ↦ (m x).val)

private theorem bornTwoHole_single_mask {I : Type*} [DecidableEq I] (M : Matrix I I ℂ) (k : Fin 2) :
    replicaMaskTensor {k} M M = (if k = 0 then replicaTensor M 1 else replicaTensor 1 M) - 1 := by
  have hI (i j : I × I) : (1 : Matrix (I × I) (I × I) ℂ) i j =
      (1 : Matrix I I ℂ) i.1 j.1 * (1 : Matrix I I ℂ) i.2 j.2 := by
    rw [← replicaTensor_one (ι := I)]
    rfl
  fin_cases k
  · change replicaMaskTensor {0} M M = replicaTensor M 1 - 1
    ext i j
    simp only [replicaMaskTensor, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
      replicaTensor, Matrix.of_apply, Matrix.sub_apply, hI]
    ring
  · change replicaMaskTensor {1} M M = replicaTensor 1 M - 1
    ext i j
    simp only [replicaMaskTensor, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
      replicaTensor, Matrix.of_apply, Matrix.sub_apply, hI]
    ring

private theorem bornTwoHole_sum_sites {κ : V → Type*} [∀ x, Fintype (κ x)]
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

private def bornTwoHoleBase (A : SiteRows G D p) (U S : Finset V) (v w : V) : ReplicaOperators G D :=
  fun x ↦
    let M := activityOperators A (insert w U)
    if x ∈ S.erase v then replicaTensor (M x) (if x ∈ Finset.univ.erase w then M x else 1) - 1 else 1

private theorem bornTwoHoleOrientation_eq_contraction (A : SiteRows G D p)
    (U S : Finset V) (v w : V) (k : Fin 2) (hw : w ∈ S)
    (hS : S ⊆ insert v (insert w U)) :
    bornTwoHoleOrientation A S v w k =
      normalizedReplicaContraction (Function.update (bornTwoHoleBase A U S v w) v
        (replicaMaskTensor {k} (activeGram A v) (activeGram A v))) := by
  let F (x : V) (m : ↥(bornTwoHoleMasks S v w k x)) :=
    replicaMaskTensor m.val (activeGram A x) (activeGram A x)
  have hSite (x : V) : (∑ m, F x m) = Function.update (bornTwoHoleBase A U S v w) v
      (replicaMaskTensor {k} (activeGram A v) (activeGram A v)) x := by
    unfold F
    rw [Finset.sum_coe_sort (bornTwoHoleMasks S v w k x)
      (fun m ↦ replicaMaskTensor m (activeGram A x) (activeGram A x))]
    by_cases hxv : x = v
    · subst x
      simp [bornTwoHoleMasks]
    · rw [Function.update_of_ne hxv]
      by_cases hxw : x = w
      · subst x
        simp [bornTwoHoleMasks, hxv, bornTwoHoleBase, hw, activityOperators, bornTwoHole_single_mask]
      · simp only [bornTwoHoleMasks, hxv, hxw, ite_false]
        by_cases hxS : x ∈ S
        · have hxU : x ∈ U := by simpa only [Finset.mem_insert, hxv, hxw, false_or] using hS hxS
          have h := wickPairMasks_site (fun x ↦ activeGram A x) Finset.univ S v x
            (activeGram A v) (activeGram A v)
          simpa [bornTwoHoleBase, activityOperators, hxv, hxw, hxS, hxU] using h
        · simp [wickPairMasks, hxv, hxS, bornTwoHoleBase, replicaMaskTensor, replicaTensor_one]
  rw [← funext hSite, bornTwoHole_sum_sites]
  unfold bornTwoHoleOrientation F
  simp_rw [bornTwoHoleSector_eq_replica]

/-- The actual two-hole activity, with zero and one orientations at the
first hole and the second hole in copy zero. -/
theorem crossRatioTwoHoleActivity_eq_bornTwoHoleOrientations (A : SiteRows G D p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S)
    (hS : S ⊆ insert v (insert w U)) :
    crossRatioTwoHoleActivity A U S v w =
      2 * (bornTwoHoleOrientation A S v w 0 - bornTwoHoleOrientation A S v w 1).re := by
  rw [crossRatioTwoHoleActivity_eq_two_mul A U S v w hvw hv hw, crossRatioRootActivity,
    bornTwoHoleOrientation_eq_contraction A U S v w 0 hw hS,
    bornTwoHoleOrientation_eq_contraction A U S v w 1 hw hS]
  congr 1
  have hV : activityOperators A (insert w U) v = 1 := by simp [activityOperators, hv, hvw]
  have hHole :
      replicaTensor (activeGram A v) 1 - replicaTensor 1 (activeGram A v) =
        replicaMaskTensor {0} (activeGram A v) (activeGram A v) -
          replicaMaskTensor {1} (activeGram A v) (activeGram A v) := by
    simp only [bornTwoHole_single_mask, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    abel
  unfold replicaActivity
  rw [hV, hHole]
  change (normalizedReplicaContraction (Function.update (bornTwoHoleBase A U S v w) v
    (replicaMaskTensor {0} (activeGram A v) (activeGram A v) -
      replicaMaskTensor {1} (activeGram A v) (activeGram A v)))).re = _
  rw [normalizedReplicaContraction, replicaContraction_update_sub, sub_div]
  rfl

private theorem bornSupportReplicaOperator_join_first (A : SiteRows G D p)
    (m n : V → Finset (Fin 2)) (j : Fin 2) :
    bornSupportReplicaOperator A (wickJoinMasks m n) (Fin.castAdd 2 j) =
      bornSupportReplicaOperator A m j := by
  funext v
  simp [bornSupportReplicaOperator, wickJoinMasks]

private theorem bornSupportReplicaOperator_join_second (A : SiteRows G D p)
    (m n : V → Finset (Fin 2)) (j : Fin 2) :
    bornSupportReplicaOperator A (wickJoinMasks m n) (Fin.natAdd 2 j) =
      bornSupportReplicaOperator A n j := by
  funext v
  simp only [bornSupportReplicaOperator, mem_wickJoinMasks_second]

private theorem bornTwoHoleSector_mul_eq_joined (A : SiteRows G D p) (m n : V → Finset (Fin 2)) :
    bornTwoHoleSector A m * bornTwoHoleSector A n =
      ∏ j, bornSupportReplicaContraction A (wickJoinMasks m n) j := by
  rw [Fin.prod_univ_add (a := 2) (b := 2)]
  simp only [bornTwoHoleSector, bornSupportReplicaContraction, bornSupportReplicaOperator_join_first,
    bornSupportReplicaOperator_join_second]

private theorem bornTwoHoleSector_real (A : SiteRows G D p) (m : V → Finset (Fin 2)) :
    ((bornTwoHoleSector A m).re : ℂ) = bornTwoHoleSector A m := by
  have hGram (v : V) (i j : SiteIndex G D v) : conj (activeGram A v i j) = activeGram A v j i := by
    simp only [activeGram, Matrix.of_apply, map_inv₀, map_sum, map_mul, map_natCast, Complex.conj_conj]
    exact congrArg ((p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hI (v : V) (i j : SiteIndex G D v) :
      conj ((1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) i j) =
        (1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) j i := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
  have hEntry (k : Fin 2) (v : V) (i j : SiteIndex G D v) :
      conj (bornSupportReplicaOperator A m k v i j) = bornSupportReplicaOperator A m k v j i := by
    by_cases hk : k ∈ m v <;> simp [bornSupportReplicaOperator, hk, hGram, hI]
  have hDouble (k : Fin 2) :
      conj (doubleContraction (bornSupportReplicaOperator A m k)) =
        doubleContraction (bornSupportReplicaOperator A m k) := by
    unfold doubleContraction
    simp_rw [map_sum, map_prod, hEntry]
    exact Finset.sum_comm
  apply Complex.conj_eq_iff_re.mp
  simp only [bornTwoHoleSector, bornSupportReplicaContraction, map_prod, map_div₀, map_pow, map_natCast, hDouble]

/-- The signed activity's orientation moments, expressed by exact positive
four-copy spin sums with the sharp history fixed. -/
def bornTwoHoleOrientationMoment (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (H : Finset V) (y : H → Fin p) (S : Finset V) (v w : V) (k l : Fin 2) : ℝ :=
  ∑ m : (x : V) → ↥(bornTwoHoleMasks S v w k x), ∑ n : (x : V) → ↥(bornTwoHoleMasks S v w l x),
    bornSupportSpinSum (G := G) D (bornSupportOutcome H y)
      (wickJoinMasks (fun x ↦ (m x).val) (fun x ↦ (n x).val))

theorem bornTwoHoleOrientationMoment_nonneg (H : Finset V) (y : H → Fin p)
    (S : Finset V) (v w : V) (k l : Fin 2) :
    0 ≤ bornTwoHoleOrientationMoment G D H y S v w k l :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ bornSupportSpinSum_nonneg _ _

/-- The second moment of the actual two-hole activity is the signed
combination of its four spin sums, with the manuscript's factor four. -/
theorem crossRatioTwoHoleActivity_sq_integral_eq_spin (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S) (hS : S ⊆ insert v (insert w U)) :
    let f := fun x : gaussianGraphSamples G D p ↦
      crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows x) H y) U S v w ^ 2
    let M := bornTwoHoleOrientationMoment G D H y S v w
    Integrable f (gaussianGraphLaw G D p) ∧
      (∫ x, f x ∂gaussianGraphLaw G D p) = 4 * (M 0 0 - M 0 1 - M 1 0 + M 1 1) := by
  classical
  intro f M
  let μ := gaussianGraphLaw G D p
  let A (x : gaussianGraphSamples G D p) := bornDefectRows (gaussianGraphRows x) H y
  let O (k : Fin 2) (x : gaussianGraphSamples G D p) := bornTwoHoleOrientation (A x) S v w k
  let Masks (k : Fin 2) := (x : V) → ↥(bornTwoHoleMasks S v w k x)
  let sec (k : Fin 2) (m : Masks k) (x : gaussianGraphSamples G D p) :=
    bornTwoHoleSector (A x) (fun u ↦ (m u).val)
  have hProd (k l : Fin 2) (x : gaussianGraphSamples G D p) :
      O k x * O l x = ∑ m : Masks k, ∑ n : Masks l, sec k m x * sec l n x := by
    unfold O bornTwoHoleOrientation
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hInt (k l : Fin 2) (m : Masks k) (n : Masks l) :
      Integrable (fun x ↦ sec k m x * sec l n x) μ := by
    simp_rw [sec, bornTwoHoleSector_mul_eq_joined]
    exact bornSupportReplicaContractions_integrable hp H y _
  have hSum (k l : Fin 2) (m : Masks k) :
      Integrable (fun x ↦ ∑ n : Masks l, sec k m x * sec l n x) μ :=
    integrable_finsetSum _ fun n _ ↦ hInt k l m n
  have hO (k l : Fin 2) : Integrable (fun x ↦ O k x * O l x) μ := by
    simp_rw [hProd]
    exact integrable_finsetSum _ fun m _ ↦ hSum k l m
  have hMoment (k l : Fin 2) : (∫ x, O k x * O l x ∂μ) = (M k l : ℂ) := by
    simp_rw [hProd]
    rw [integral_finsetSum _ (fun m _ ↦ hSum k l m)]
    simp only [M, bornTwoHoleOrientationMoment, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ (fun n _ ↦ hInt k l m n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [sec, bornTwoHoleSector_mul_eq_joined]
    exact bornSupportReplicaContractions_integral (G := G) hp hD H y _
  have hReal (k : Fin 2) (x : gaussianGraphSamples G D p) : ((O k x).re : ℂ) = O k x := by
    simp only [O, bornTwoHoleOrientation, Complex.re_sum, Complex.ofReal_sum, bornTwoHoleSector_real]
  let r (x : gaussianGraphSamples G D p) :=
    4 * (O 0 x * O 0 x - O 0 x * O 1 x - O 1 x * O 0 x + O 1 x * O 1 x)
  have hEq (x : gaussianGraphSamples G D p) : (f x : ℂ) = r x := by
    unfold f r
    rw [crossRatioTwoHoleActivity_eq_bornTwoHoleOrientations _ _ _ _ _ hvw hv hw hS]
    change (((2 * (O 0 x - O 1 x).re) ^ 2 : ℝ) : ℂ) = _
    push_cast
    rw [Complex.sub_re, Complex.ofReal_sub, hReal, hReal]
    ring
  have hR : Integrable r μ := ((((hO 0 0).sub (hO 0 1)).sub (hO 1 0)).add (hO 1 1)).const_mul _
  have hre (x : gaussianGraphSamples G D p) : (r x).re = f x := by
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (hEq x)).symm
  refine ⟨hR.re.congr (ae_of_all _ hre), ?_⟩
  have hRMean : (∫ x, r x ∂μ) = (4 : ℂ) * (M 0 0 - M 0 1 - M 1 0 + M 1 1 : ℝ) := by
    unfold r
    rw [integral_const_mul]
    have hadd := integral_add (((hO 0 0).sub (hO 0 1)).sub (hO 1 0)) (hO 1 1)
    have hsub := integral_sub ((hO 0 0).sub (hO 0 1)) (hO 1 0)
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_sub (hO 0 0) (hO 0 1)]
    simp only [hMoment, Complex.ofReal_sub, Complex.ofReal_add]
  have hIntRe : (∫ x, (r x).re ∂μ) = (∫ x, r x ∂μ).re := integral_re hR
  calc
    _ = ∫ x, (r x).re ∂μ := (integral_congr_ae (ae_of_all _ hre)).symm
    _ = _ := by
      rw [hIntRe, hRMean, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Dropping the two nonnegative mixed orientations leaves the sum of
the two diagonal partition functions in the manuscript's bound. -/
theorem crossRatioTwoHoleActivity_sq_lintegral_le_spin (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S) (hS : S ⊆ insert v (insert w U)) :
    (∫⁻ x, ENNReal.ofReal (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows x) H y) U S v w ^ 2)
      ∂gaussianGraphLaw G D p) ≤
      ENNReal.ofReal (4 * (bornTwoHoleOrientationMoment G D H y S v w 0 0 +
        bornTwoHoleOrientationMoment G D H y S v w 1 1)) := by
  have h := crossRatioTwoHoleActivity_sq_integral_eq_spin (G := G) hp hD H y U S v w hvw hv hw hS
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ ↦ sq_nonneg _), h.2]
  apply ENNReal.ofReal_le_ofReal
  linarith only [bornTwoHoleOrientationMoment_nonneg (G := G) (D := D) H y S v w 0 1,
    bornTwoHoleOrientationMoment_nonneg (G := G) (D := D) H y S v w 1 0]

/-- A frozen hole moves exactly the selected label of each replica pair. -/
def bornTwoHoleFrozenSpin (k l : Fin 2) : WickSpin := Equiv.swap (Fin.castAdd 2 k) (Fin.natAdd 2 l)

theorem bornTwoHoleFrozenSpin_length : ∀ k l, wickSpinLength (bornTwoHoleFrozenSpin k l) = 1 := by
  decide +kernel

theorem bornTwoHoleFrozenSpin_mem : ∀ k l, bornTwoHoleFrozenSpin k l ∈ wickSpinStates := by
  decide +kernel

private theorem bornTwoHoleFrozenSpin_of_support :
    ∀ (k l : Fin 2) (σ : WickSpin),
      σ.support = {Fin.castAdd 2 k, Fin.natAdd 2 l} → σ = bornTwoHoleFrozenSpin k l := by
  decide +kernel

omit [Fintype V] [LinearOrder V] in
private theorem bornJoin_singleton {m n : V → Finset (Fin 2)} {x : V} {k l : Fin 2}
    (hm : m x = {k}) (hn : n x = {l}) :
    wickJoinMasks m n x = {Fin.castAdd 2 k, Fin.natAdd 2 l} := by
  ext j
  refine @Fin.addCases 2 2 (fun j ↦ j ∈ wickJoinMasks m n x ↔ j ∈ _) ?_ ?_ j
  · intro i
    rw [mem_wickJoinMasks_first, hm]
    fin_cases i <;> fin_cases k <;> fin_cases l <;> decide
  · intro i
    rw [mem_wickJoinMasks_second, hn]
    fin_cases i <;> fin_cases k <;> fin_cases l <;> decide

/-- Ambient spin fields with the two prescribed hole transpositions. -/
def bornTwoHoleFields (S : Finset V) (v w : V) (k l : Fin 2) : Finset (V → WickSpin) :=
  (wickSupportFields S).filter fun σ ↦ σ v = bornTwoHoleFrozenSpin k l ∧ σ w = bornTwoHoleFrozenSpin 0 0

private abbrev BornTwoHoleMasks (S : Finset V) (v w : V) (k : Fin 2) :=
  (x : V) → ↥(bornTwoHoleMasks S v w k x)

private abbrev BornTwoHoleSpinIndex (S : Finset V) (v w : V) (k l : Fin 2) :=
  Σ m : BornTwoHoleMasks S v w k, Σ n : BornTwoHoleMasks S v w l,
    (x : V) → Equiv.Perm (wickJoinMasks (fun u ↦ (m u).val) (fun u ↦ (n u).val) x)

private def BornTwoHoleSpinIndex.Valid {S : Finset V} {v w : V} {k l : Fin 2}
    (i : BornTwoHoleSpinIndex S v w k l) : Prop := ∀ x, (i.2.2 x).support = Finset.univ

private def BornTwoHoleSpinIndex.field {S : Finset V} {v w : V} {k l : Fin 2}
    (i : BornTwoHoleSpinIndex S v w k l) : V → WickSpin :=
  fun x ↦ Equiv.Perm.ofSubtype (i.2.2 x)

private theorem bornTwoHoleSpinIndex_field_injective (S : Finset V) (v w : V) (k l : Fin 2) :
    Function.Injective (fun i : {i : BornTwoHoleSpinIndex S v w k l // i.Valid} ↦ i.val.field) := by
  rintro ⟨⟨m, n, π⟩, hp⟩ ⟨⟨m', n', τ⟩, ht⟩ he
  have hs : wickJoinMasks (fun u ↦ (m u).val) (fun u ↦ (n u).val) =
      wickJoinMasks (fun u ↦ (m' u).val) (fun u ↦ (n' u).val) := by
    funext x
    exact (support_ofSubtype_eq_mask (π x) (hp x)).symm.trans
      ((congrArg Equiv.Perm.support (congrFun he x)).trans (support_ofSubtype_eq_mask (τ x) (ht x)))
  obtain ⟨hm, hn⟩ := wickJoinMasks_injective hs
  have hm' : m = m' := funext fun x ↦ Subtype.ext (congrFun hm x)
  have hn' : n = n' := funext fun x ↦ Subtype.ext (congrFun hn x)
  subst m'
  subst n'
  have hp' : π = τ := by
    funext x
    apply Equiv.ext
    intro j
    apply Subtype.ext
    have hj := congrArg (fun σ : WickSpin ↦ σ j.val) (congrFun he x)
    change (Equiv.Perm.ofSubtype (π x)) j.val = (Equiv.Perm.ofSubtype (τ x)) j.val at hj
    rw [Equiv.Perm.ofSubtype_apply_of_mem (π x) j.property,
      Equiv.Perm.ofSubtype_apply_of_mem (τ x) j.property] at hj
    exact hj
  subst τ
  rfl

private theorem bornTwoHoleMask_nonempty {S : Finset V} {v w x : V} {k : Fin 2}
    {m : Finset (Fin 2)} (hx : x ∈ S) (hm : m ∈ bornTwoHoleMasks S v w k x) : m.Nonempty := by
  by_cases hv : x = v
  · have he : m = {k} := by simpa only [bornTwoHoleMasks, ite_eq_left hv, Finset.mem_singleton] using hm
    simp [he]
  · by_cases hw : x = w
    · have he : m = {0} := by
        simpa only [bornTwoHoleMasks, ite_eq_right hv, ite_eq_left hw, Finset.mem_singleton] using hm
      simp [he]
    · exact wickPairMask_nonempty (B := Finset.univ) (v := v) hx
        (by simpa [bornTwoHoleMasks, hv, hw] using hm)

private theorem bornTwoHoleMask_empty {S : Finset V} {v w x : V} {k : Fin 2}
    {m : Finset (Fin 2)} (hv : v ∈ S) (hw : w ∈ S)
    (hx : x ∉ S) (hm : m ∈ bornTwoHoleMasks S v w k x) : m = ∅ := by
  have hvx : x ≠ v := fun h ↦ hx (h ▸ hv)
  have hwx : x ≠ w := fun h ↦ hx (h ▸ hw)
  exact wickPairMask_eq_empty (B := Finset.univ) hv hx (by simpa [bornTwoHoleMasks, hvx, hwx] using hm)

private theorem bornTwoHoleSpinIndex_field_mem {S : Finset V} {v w : V} {k l : Fin 2}
    (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S)
    (i : {i : BornTwoHoleSpinIndex S v w k l // i.Valid}) : i.val.field ∈ bornTwoHoleFields S v w k l := by
  let m (x : V) := (i.val.1 x).val
  let n (x : V) := (i.val.2.1 x).val
  have hs (x : V) := support_ofSubtype_eq_mask (i.val.2.2 x) (i.property x)
  have hBase : i.val.field ∈ wickSupportFields S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx
      exact wickSpin_mem_states_of_masks m n x (bornTwoHoleMask_nonempty hx (i.val.1 x).property)
        (bornTwoHoleMask_nonempty hx (i.val.2.1 x).property) (hs x)
    · intro x hx
      have he : wickJoinMasks m n x = ∅ := wickJoinMasks_eq_empty (m := m) (m' := n)
        (bornTwoHoleMask_empty hv hw hx (i.val.1 x).property)
        (bornTwoHoleMask_empty hv hw hx (i.val.2.1 x).property)
      exact Equiv.Perm.support_eq_empty_iff.mp ((hs x).trans he)
  have hM : m v = {k} := by simpa [m, bornTwoHoleMasks] using (i.val.1 v).property
  have hN : n v = {l} := by simpa [n, bornTwoHoleMasks] using (i.val.2.1 v).property
  have hMw : m w = {0} := by simpa [m, bornTwoHoleMasks, hvw.symm] using (i.val.1 w).property
  have hNw : n w = {0} := by simpa [n, bornTwoHoleMasks, hvw.symm] using (i.val.2.1 w).property
  exact Finset.mem_filter.mpr ⟨hBase,
    bornTwoHoleFrozenSpin_of_support k l _ ((hs v).trans (bornJoin_singleton hM hN)),
    bornTwoHoleFrozenSpin_of_support 0 0 _ ((hs w).trans (bornJoin_singleton hMw hNw))⟩

/-- The orientation sum is bounded by a field sum on exactly the 21 states,
with the two holes frozen and each site's actual physical row count. -/
theorem bornTwoHoleOrientationMoment_le_fields (H : Finset V) (y : H → Fin p)
    (S : Finset V) (v w : V) (k l : Fin 2) (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S) :
    bornTwoHoleOrientationMoment G D H y S v w k l ≤
      ∑ σ ∈ bornTwoHoleFields S v w k l,
        (∏ x, ((bornSupportRowCount (bornSupportOutcome H y x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
          wickGraphSpinWeight G D σ := by
  classical
  let K := BornTwoHoleSpinIndex S v w k l
  let L := {i : K // i.Valid}
  let field (i : L) := i.val.field
  let weight (σ : V → WickSpin) :=
    (∏ x, ((bornSupportRowCount (bornSupportOutcome H y x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
      wickGraphSpinWeight G D σ
  let contribution (i : K) :=
    (∏ x, bornSupportReplicaCoefficient (bornSupportOutcome H y x) _ (i.2.2 x)) *
      wickGraphSpinWeight G D i.field
  have hZero (i : K) (hi : ¬i.Valid) : contribution i = 0 := by
    obtain ⟨x, hx⟩ := not_forall.mp hi
    have hz : bornSupportReplicaCoefficient (bornSupportOutcome H y x) _ (i.2.2 x) = 0 :=
      ite_eq_right hx
    unfold contribution
    rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, zero_mul]
  have hValid (i : L) : contribution i.val = weight (field i) := by
    unfold contribution weight field
    congr 1
    exact Finset.prod_congr rfl fun x _ ↦ by
      simp only [bornSupportReplicaCoefficient, i.property x, ite_true, BornTwoHoleSpinIndex.field,
        wickSpinLength_ofSubtype]
  calc
    _ = ∑ i : K, contribution i := by
      unfold bornTwoHoleOrientationMoment bornSupportSpinSum contribution
      simp only [K, Fintype.sum_sigma, wickGraphSpinWeight, BornTwoHoleSpinIndex.field]
    _ = ∑ i : L, contribution i.val := by
      have hL : (Finset.univ : Finset L) = (Finset.univ : Finset K).subtype (fun i ↦ i.Valid) := by ext; simp
      rw [hL, Finset.sum_subtype_eq_sum_filter contribution]
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        hZero i (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    _ = ∑ σ ∈ Finset.univ.image field, weight σ := by
      simp_rw [hValid]
      symm
      exact Finset.sum_image fun a _ b _ e ↦ bornTwoHoleSpinIndex_field_injective S v w k l e
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro σ hσ
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ
        exact bornTwoHoleSpinIndex_field_mem hvw hv hw i
      · intro σ _ _
        exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ pow_nonneg (by positivity) _)
          (wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) σ)

private theorem bornSpinStates_nonempty : wickSpinStates.Nonempty :=
  ⟨bornTwoHoleFrozenSpin 0 0, bornTwoHoleFrozenSpin_mem 0 0⟩

/-- Physical weight relative to the reference inverse row count at an
occupied site. -/
def bornSupportRelativeSiteWeight (n : ℕ) (σ : WickSpin) : ℝ :=
  ((n : ℝ)⁻¹) ^ (wickSpinLength σ - 1)

/-- The manuscript's exact 21-state tree message (K_{D,n}). At a sharp
site the row count is one. -/
def bornSupportTreeMessage (d : ℝ) (n : ℕ) : ℝ :=
  wickSpinStates.sup' bornSpinStates_nonempty fun σ ↦
    ∑ τ ∈ wickSpinStates, bornSupportRelativeSiteWeight n τ * wickSpinEdgeWeight d σ τ

theorem bornSupportTreeMessage_row_le (d : ℝ) (n : ℕ) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    (∑ τ ∈ wickSpinStates, bornSupportRelativeSiteWeight n τ * wickSpinEdgeWeight d σ τ) ≤
      bornSupportTreeMessage d n :=
  Finset.le_sup' (fun σ ↦ ∑ τ ∈ wickSpinStates,
    bornSupportRelativeSiteWeight n τ * wickSpinEdgeWeight d σ τ) hσ

theorem bornSupportTreeMessage_nonneg {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ bornSupportTreeMessage d n :=
  (Finset.sum_nonneg fun τ _ ↦ mul_nonneg (by unfold bornSupportRelativeSiteWeight; positivity)
    (wickSpinEdgeWeight_nonneg hd (bornTwoHoleFrozenSpin 0 0) τ)).trans
      (bornSupportTreeMessage_row_le d n (bornTwoHoleFrozenSpin_mem 0 0))

/-- The same exact message at a sharp site is the known polynomial in
(1/D), with coefficients 1, 6, 10 and 4. -/
theorem bornSupportTreeMessage_one {d : ℝ} (hd : 1 ≤ d) : bornSupportTreeMessage d 1 = spinCharge d := by
  have hOne (σ : WickSpin) : bornSupportRelativeSiteWeight 1 σ = 1 := by
    simp [bornSupportRelativeSiteWeight]
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ _
    simpa only [hOne, one_mul] using wickSpinRow_le hd σ
  · obtain ⟨σ, hσ, he⟩ := wickSpinRow_attains d
    simpa only [hOne, one_mul, he] using bornSupportTreeMessage_row_le d 1 hσ

/-- A rooted growth order with at least one predecessor per vertex. The
degree may exceed two since this bound drops all but one incoming edge. -/
inductive BornSupportGrowth (G : SimpleGraph V) (r : V) : Finset V → Prop
  | root : BornSupportGrowth G r {r}
  | append {T : Finset V} {a x : V} : BornSupportGrowth G r T → x ∉ T → a ∈ T →
      G.Adj x a → BornSupportGrowth G r (insert x T)

omit [Fintype V] [DecidableRel G.Adj] in
theorem BornSupportGrowth.root_mem {r : V} {S : Finset V} (h : BornSupportGrowth G r S) : r ∈ S := by
  induction h with
  | root => simp
  | append _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private theorem bornSupportWalk_crosses {S T : Finset V} {r x : S}
    (walk : (G.induce (S : Set V)).Walk r x) :
    r.val ∈ T → x.val ∉ T → ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ G.Adj b a := by
  induction walk with
  | nil => exact fun ha hb ↦ (hb ha).elim
  | @cons u v x huv rest ih =>
    intro hu hx
    by_cases hv : v.val ∈ T
    · exact ih hv hx
    · exact ⟨u.val, hu, v.val, v.property, hv, huv.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every vertex reachable from the root can be included in a growth order
that always has a predecessor in the current support. -/
theorem bornSupportGrowth_of_reachable {S : Finset V} {r : V} (hr : r ∈ S)
    (hConn : ∀ x (hx : x ∈ S),
      (G.induce (S : Set V)).Reachable ⟨r, hr⟩ ⟨x, hx⟩) : BornSupportGrowth G r S := by
  classical
  have extend (T : Finset V) (hT : T ⊆ S) (hg : BornSupportGrowth G r T) : BornSupportGrowth G r S := by
    induction hN : (S \ T).card using Nat.strong_induction_on generalizing T with
    | h n ih =>
      by_cases he : T = S
      · simpa only [he] using hg
      · obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp (fun h ↦ he (Finset.Subset.antisymm hT h))
        obtain ⟨walk⟩ := hConn x hxS
        obtain ⟨a, ha, b, hbS, hbT, hba⟩ := bornSupportWalk_crosses walk hg.root_mem hxT
        have hIns : insert b T ⊆ S := Finset.insert_subset hbS hT
        have hDiff : S \ insert b T = (S \ T).erase b := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
          tauto
        have hlt : (S \ insert b T).card < n := by
          rw [← hN, hDiff]
          exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
        exact ih _ hlt (insert b T) hIns (hg.append hbT ha hba) rfl
  exact extend {r} (Finset.singleton_subset_iff.mpr hr) .root

omit [DecidableRel G.Adj] in
/-- Each support of the two-hole expansion is connected in its induced graph. -/
theorem bornSupportConnected_of_crossRatioSupports {U S : Finset V} {v w : V}
    (hS : S ∈ crossRatioSupports G U v w) : (G.induce (S : Set V)).Connected := by
  have h := (mem_crossRatioSupports U v w S).mp hS
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨v, h.1⟩, fun x ↦ ?_⟩
  have hEq : insert v (S.erase v) = S := Finset.insert_erase h.1
  have hxR : x.val ∈ replicaRootComponent G (S.erase v) v := by rw [h.2.2.1]; exact x.property
  obtain ⟨_, hReach⟩ := (mem_replicaRootComponent G (S.erase v) v x.val).mp hxR
  let e : G.induce (↑(insert v (S.erase v)) : Set V) →g G.induce (S : Set V) :=
    ⟨fun a ↦ ⟨a.val, by
      have ha : a.val ∈ insert v (S.erase v) := a.property
      exact Eq.mp (congrArg (fun T : Finset V ↦ a.val ∈ T) hEq) ha⟩, fun hAdj ↦ hAdj⟩
  exact hReach.map e

omit [DecidableRel G.Adj] in
/-- The connecting supports admit a growth order with a predecessor at
every step. -/
theorem bornSupportGrowth_of_crossRatioSupports {U S : Finset V} {v w : V}
    (hS : S ∈ crossRatioSupports G U v w) : BornSupportGrowth G v S := by
  have hv := ((mem_crossRatioSupports U v w S).mp hS).1
  exact bornSupportGrowth_of_reachable hv fun x hx ↦
    (bornSupportConnected_of_crossRatioSupports hS).preconnected ⟨v, hv⟩ ⟨x, hx⟩

private def bornTwoHoleChoices (v w : V) (k l : Fin 2) (x : V) : Finset WickSpin :=
  if x = v then {bornTwoHoleFrozenSpin k l}
  else if x = w then {bornTwoHoleFrozenSpin 0 0} else wickSpinStates

omit [Fintype V] in
private theorem bornTwoHoleChoices_subset (v w : V) (k l : Fin 2) (x : V) :
    bornTwoHoleChoices v w k l x ⊆ wickSpinStates := by
  unfold bornTwoHoleChoices
  split_ifs
  · simpa using bornTwoHoleFrozenSpin_mem k l
  · simpa using bornTwoHoleFrozenSpin_mem 0 0
  · exact le_rfl

omit [Fintype V] in
private theorem bornSupportGrowth_spinSum_le {v : V} {S : Finset V} (hg : BornSupportGrowth G v S)
    (d : ℝ) (hd : 1 ≤ d) (w : V) (k l : Fin 2) (n : V → ℕ) :
    supportSpinSum G (bornTwoHoleChoices v w k l) (wickSpinEdgeWeight d)
      (fun x ↦ bornSupportRelativeSiteWeight (n x)) S ≤
      ∏ x ∈ S.erase v, if x = w then 1 else bornSupportTreeMessage d (n x) := by
  classical
  let choices := bornTwoHoleChoices v w k l
  let W (x : V) := bornSupportRelativeSiteWeight (n x)
  let C (x : V) := if x = w then (1 : ℝ) else bornSupportTreeMessage d (n x)
  have hD₀ : 0 ≤ d := zero_le_one.trans hd
  have hW (x : V) (t : WickSpin) : 0 ≤ W x t := by unfold W bornSupportRelativeSiteWeight; positivity
  have hC (x : V) : 0 ≤ C x := by
    unfold C
    split_ifs
    · norm_num
    · exact bornSupportTreeMessage_nonneg hD₀ _
  have hSym (a b : WickSpin) : wickSpinEdgeWeight d a b = wickSpinEdgeWeight d b a := by
    simp only [wickSpinEdgeWeight, wickSpinDistance_comm a b]
  change supportSpinSum G choices (wickSpinEdgeWeight d) W S ≤ ∏ x ∈ S.erase v, C x
  induction hg with
  | root =>
    have he : ({v} : Finset V) = insert v ∅ := by simp
    rw [he, supportSpinSum_insert G choices _ hSym W ∅ (by simp)]
    simp [choices, bornTwoHoleChoices, supportEdgeProduct, W, bornSupportRelativeSiteWeight,
      bornTwoHoleFrozenSpin_length]
  | @append T a x hprev hx ha hxa ih =>
    have hvT := hprev.root_mem
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hvT)
    have hsub : ({a} : Finset V) ⊆ T.filter (G.Adj x) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨ha, hxa⟩)
    have hLocal (σ : ∀ z ∈ T, WickSpin) (hσ : σ ∈ T.pi choices) :
        (∑ t ∈ choices x, W x t * ∏ z ∈ T.filter (G.Adj x), wickSpinEdgeWeight d (spinAt T σ z) t) ≤ C x := by
      have haSpin : spinAt T σ a ∈ wickSpinStates := by
        rw [spinAt, dite_eq_left ha]
        exact bornTwoHoleChoices_subset v w k l a (Finset.mem_pi.mp hσ a ha)
      have hEdge (t : WickSpin) :
          (∏ z ∈ T.filter (G.Adj x), wickSpinEdgeWeight d (spinAt T σ z) t) ≤
            wickSpinEdgeWeight d (spinAt T σ a) t := by
        calc
          _ ≤ ∏ z ∈ ({a} : Finset V), wickSpinEdgeWeight d (spinAt T σ z) t :=
            Finset.prod_le_prod_of_subset_of_le_one₀ hsub
              (fun _ _ ↦ wickSpinEdgeWeight_nonneg hD₀ _ _) (fun _ _ _ ↦ wickSpinEdgeWeight_le_one hd _ _)
          _ = _ := Finset.prod_singleton _ _
      calc
        _ ≤ ∑ t ∈ choices x, W x t * wickSpinEdgeWeight d (spinAt T σ a) t :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hEdge t) (hW x t)
        _ ≤ _ := by
          by_cases hxw : x = w
          · have he : choices x = {bornTwoHoleFrozenSpin 0 0} := by
              simp only [choices, bornTwoHoleChoices, ite_eq_right hxv, ite_eq_left hxw]
            rw [he, Finset.sum_singleton]
            simp only [C, ite_eq_left hxw, W, bornSupportRelativeSiteWeight,
              bornTwoHoleFrozenSpin_length, Nat.sub_self, pow_zero, one_mul]
            exact wickSpinEdgeWeight_le_one hd _ _
          · simp only [choices, bornTwoHoleChoices, hxv, hxw, ite_false, C, W]
            exact bornSupportTreeMessage_row_le d (n x) haSpin
    have hStep : supportSpinSum G choices (wickSpinEdgeWeight d) W (insert x T) ≤
        supportSpinSum G choices (wickSpinEdgeWeight d) W T * C x := by
      rw [supportSpinSum_insert G choices _ hSym W T hx, supportSpinSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left (hLocal σ hσ)
        (mul_nonneg (Finset.prod_nonneg fun z _ ↦ hW z _) (supportEdgeProduct_nonneg G _ _ fun _ _ _ _ ↦
          wickSpinEdgeWeight_nonneg hD₀ _ _))
    refine hStep.trans ((mul_le_mul_of_nonneg_right ih (hC x)).trans_eq ?_)
    rw [Finset.erase_insert_of_ne hxv, Finset.prod_insert (fun hm ↦ hx (Finset.mem_of_mem_erase hm)), mul_comm]

private theorem bornTwoHoleField_sum_eq_supportSpinSum (d : ℝ) (S : Finset V) (v w : V) (k l : Fin 2)
    (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S) (W : V → WickSpin → ℝ) :
    (∑ σ ∈ bornTwoHoleFields S v w k l, (∏ x ∈ S, W x (σ x)) * wickInteriorWeight G d S σ) =
      supportSpinSum G (bornTwoHoleChoices v w k l) (wickSpinEdgeWeight d) W S := by
  classical
  let restrict (σ : V → WickSpin) : ∀ x ∈ S, WickSpin := fun x _ ↦ σ x
  have hExtend (σ : V → WickSpin) (hσ : σ ∈ bornTwoHoleFields S v w k l) : spinAt S (restrict σ) = σ := by
    have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.2
    funext x
    by_cases hx : x ∈ S
    · exact dite_eq_left hx
    · exact (dite_eq_right hx).trans (hout x hx).symm
  unfold supportSpinSum
  refine Finset.sum_nbij' restrict (spinAt S) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hfield, h₀, h₁⟩ := Finset.mem_filter.mp hσ
    have hin := (Finset.mem_filter.mp hfield).2.1
    apply Finset.mem_pi.mpr
    intro x hx
    change σ x ∈ bornTwoHoleChoices v w k l x
    by_cases hxv : x = v
    · subst x
      simp [bornTwoHoleChoices, h₀]
    · by_cases hxw : x = w
      · subst x
        simp [bornTwoHoleChoices, hvw.symm, h₁]
      · simpa only [bornTwoHoleChoices, ite_eq_right hxv, ite_eq_right hxw] using hin x hx
  · intro σ hσ
    have hChoices := Finset.mem_pi.mp hσ
    have h₀ : σ v hv = bornTwoHoleFrozenSpin k l := by simpa [bornTwoHoleChoices] using hChoices v hv
    have h₁ : σ w hw = bornTwoHoleFrozenSpin 0 0 := by simpa [bornTwoHoleChoices, hvw.symm] using hChoices w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      (dite_eq_left hv).trans h₀, (dite_eq_left hw).trans h₁⟩
    · intro x hx
      rw [spinAt, dite_eq_left hx]
      exact bornTwoHoleChoices_subset v w k l x (hChoices x hx)
    · intro x hx
      exact dite_eq_right hx
  · intro σ hσ
    exact hExtend σ hσ
  · intro σ _
    funext x hx
    exact dite_eq_left hx
  · intro σ hσ
    rw [hExtend σ hσ, wickInteriorWeight]

/-- Boundary penalty, reference inverse row counts and the exact 21-state
message at each occupied vertex except the two frozen holes. -/
def bornSupportTwoHoleTreeBound (d : ℝ) (n : V → ℕ) (S : Finset V) (v w : V) : ℝ :=
  (∏ x ∈ S, (n x : ℝ)⁻¹) * d⁻¹ ^ supportBoundaryCount G S *
    ∏ x ∈ (S.erase v).erase w, bornSupportTreeMessage d (n x)

theorem bornTwoHoleOrientationMoment_le_tree (hD : 0 < D) (H : Finset V) (y : H → Fin p)
    (S : Finset V) (v w : V) (k l : Fin 2) (hvw : v ≠ w)
    (hg : BornSupportGrowth G v S) (hw : w ∈ S) :
    bornTwoHoleOrientationMoment G D H y S v w k l ≤
      bornSupportTwoHoleTreeBound (G := G) D (fun x ↦ bornSupportRowCount (bornSupportOutcome H y x)) S v w := by
  classical
  let n (x : V) := bornSupportRowCount (bornSupportOutcome H y x)
  let A := ∏ x ∈ S, (n x : ℝ)⁻¹
  let B := (D : ℝ)⁻¹ ^ supportBoundaryCount G S
  let W (x : V) := bornSupportRelativeSiteWeight (n x)
  have hAB : 0 ≤ A * B := by unfold A B; positivity
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hv := hg.root_mem
  have hPhys (σ : V → WickSpin) (hσ : σ ∈ bornTwoHoleFields S v w k l) :
      (∏ x, ((n x : ℝ)⁻¹) ^ wickSpinLength (σ x)) = A * ∏ x ∈ S, W x (σ x) := by
    obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    calc
      _ = ∏ x ∈ S, ((n x : ℝ)⁻¹) ^ wickSpinLength (σ x) := by
        symm
        exact Finset.prod_subset (Finset.subset_univ S) fun x _ hx ↦ by
          simp [hout x hx, wickSpinLength]
      _ = ∏ x ∈ S, (n x : ℝ)⁻¹ * W x (σ x) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hLen := wickSpinLength_pos_of_mem _ (hin x hx)
        unfold W bornSupportRelativeSiteWeight
        calc
          _ = ((n x : ℝ)⁻¹) ^ (1 + (wickSpinLength (σ x) - 1)) := by congr 1; omega
          _ = _ := by rw [pow_add, pow_one]
      _ = _ := Finset.prod_mul_distrib
  have hEdge (σ : V → WickSpin) (hσ : σ ∈ bornTwoHoleFields S v w k l) :
      wickGraphSpinWeight G D σ ≤ wickInteriorWeight G D S σ * B :=
    wickGraphSpinWeight_le_peeled le_rfl hD₁ S (Finset.mem_filter.mp hσ).1
  calc
    _ ≤ ∑ σ ∈ bornTwoHoleFields S v w k l,
        (∏ x, ((n x : ℝ)⁻¹) ^ wickSpinLength (σ x)) * wickGraphSpinWeight G D σ :=
      bornTwoHoleOrientationMoment_le_fields H y S v w k l hvw hv hw
    _ ≤ ∑ σ ∈ bornTwoHoleFields S v w k l,
        (A * ∏ x ∈ S, W x (σ x)) * (wickInteriorWeight G D S σ * B) := by
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      rw [hPhys σ hσ]
      exact mul_le_mul_of_nonneg_left (hEdge σ hσ) (by unfold A W bornSupportRelativeSiteWeight; positivity)
    _ = A * B * ∑ σ ∈ bornTwoHoleFields S v w k l,
        (∏ x ∈ S, W x (σ x)) * wickInteriorWeight G D S σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ A * B * ∏ x ∈ S.erase v, if x = w then 1 else bornSupportTreeMessage D (n x) := by
      rw [bornTwoHoleField_sum_eq_supportSpinSum (G := G) D S v w k l hvw hv hw W]
      exact mul_le_mul_of_nonneg_left (bornSupportGrowth_spinSum_le hg D hD₁ w k l n) hAB
    _ = _ := by
      have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hw⟩
      rw [← Finset.prod_erase_mul _ _ hw']
      simp only [ite_true, mul_one, bornSupportTwoHoleTreeBound, A, B]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)

/-- The exact doubled-activity tree bound with row count (p) at ordinary
sites and one at sharp sites. No threshold is imposed on the tree messages. -/
theorem crossRatioTwoHoleActivity_sq_lintegral_le_tree (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∈ S) (hS : S ⊆ insert v (insert w U))
    (hg : BornSupportGrowth G v S) :
    (∫⁻ x, ENNReal.ofReal (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows x) H y) U S v w ^ 2)
      ∂gaussianGraphLaw G D p) ≤
      ENNReal.ofReal (8 * bornSupportTwoHoleTreeBound (G := G) D
        (fun x ↦ bornSupportRowCount (bornSupportOutcome H y x)) S v w) := by
  refine (crossRatioTwoHoleActivity_sq_lintegral_le_spin hp hD H y U S v w hvw hv hw hS).trans ?_
  apply ENNReal.ofReal_le_ofReal
  linarith only [bornTwoHoleOrientationMoment_le_tree hD H y S v w 0 0 hvw hg hw,
    bornTwoHoleOrientationMoment_le_tree hD H y S v w 1 1 hvw hg hw]

/-- On the actual support family of the cross-ratio identity the tree
envelope holds for all fixed outcomes. -/
theorem crossRatioTwoHoleActivity_sq_lintegral_le_tree_of_mem (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hS : S ∈ crossRatioSupports G U v w) :
    (∫⁻ x, ENNReal.ofReal (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows x) H y) U S v w ^ 2)
      ∂gaussianGraphLaw G D p) ≤
      ENNReal.ofReal (8 * bornSupportTwoHoleTreeBound (G := G) D
        (fun x ↦ bornSupportRowCount (bornSupportOutcome H y x)) S v w) := by
  have h := (mem_crossRatioSupports U v w S).mp hS
  exact crossRatioTwoHoleActivity_sq_lintegral_le_tree hp hD H y U S v w hvw hv h.2.1 h.2.2.2
    (bornSupportGrowth_of_crossRatioSupports hS)

/-- The two unmeasured holes give the prefactor (8/p^2). Every other
occupied site pays its own exact tree charge, with no dependence on the
values of the fixed outcomes. -/
theorem crossRatioTwoHoleActivity_sq_lintegral_le_sharp_tree (hp : p ≠ 0) (hD : 0 < D)
    (H : Finset V) (y : H → Fin p) (U S : Finset V) (v w : V)
    (hvw : v ≠ w) (hv : v ∉ U) (hvH : v ∉ H) (hwH : w ∉ H) (hS : S ∈ crossRatioSupports G U v w) :
    let n (x : V) : ℕ := if x ∈ H then 1 else p
    (∫⁻ x, ENNReal.ofReal (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows x) H y) U S v w ^ 2)
      ∂gaussianGraphLaw G D p) ≤ ENNReal.ofReal
        (8 / (p : ℝ) ^ 2 * (D : ℝ)⁻¹ ^ supportBoundaryCount G S *
          ∏ x ∈ (S.erase v).erase w, bornSupportTreeMessage D (n x) / (n x : ℝ)) := by
  intro n
  have hCounts : (fun x ↦ bornSupportRowCount (bornSupportOutcome H y x)) = n := by
    funext x
    by_cases hx : x ∈ H <;> simp [n, bornSupportRowCount, bornSupportOutcome, hx]
  have h := crossRatioTwoHoleActivity_sq_lintegral_le_tree_of_mem hp hD H y U S v w hvw hv hS
  rw [hCounts] at h
  refine h.trans_eq ?_
  congr 1
  obtain ⟨hvS, hwS, _⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩
  have hProd : (∏ x ∈ S, (n x : ℝ)⁻¹) =
      ((p : ℝ)⁻¹) ^ 2 * ∏ x ∈ (S.erase v).erase w, (n x : ℝ)⁻¹ := by
    rw [← Finset.prod_erase_mul _ _ hvS, ← Finset.prod_erase_mul _ _ hw']
    simp only [n, ite_eq_right hvH, ite_eq_right hwH]
    ring
  rw [bornSupportTwoHoleTreeBound, hProd]
  simp_rw [div_eq_mul_inv, inv_pow, Finset.prod_mul_distrib]
  ring

end TwoHoles

end PEPSProofs.ReadoutBorn

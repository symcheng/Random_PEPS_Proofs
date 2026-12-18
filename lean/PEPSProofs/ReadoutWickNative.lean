import PEPSProofs.ReadoutWickNetwork

/-! Identification of the Wick network with the product of native contractions. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Each native contraction has centered Grams precisely at its active sites. -/
noncomputable def wickReplicaOperators (w : V → J → Fin 2 → ℝ) (S : V → Finset J)
    (x : gaussianGraphSamples G D 2) (j : J) : SiteOperators G D :=
  fun v ↦ if j ∈ S v then weightedGram (gaussianGraphRows x) (fun v ↦ w v j) v - 1 else 1

private theorem wickReplicaSite_eq_prod_native (w : V → J → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (S : V → Finset J)
    (x : gaussianGraphSamples G D 2) (v : V) (a b : J → SiteIndex G D v) :
    wickReplicaSite (w v) (S v) v a b (x v) =
      ∏ j, wickReplicaOperators w S x j v (a j) (b j) := by
  classical
  unfold wickReplicaSite
  have act : (∏ j : S v, wickWeightedSitePair (w v j.val)
      (Fintype.equivFin _ (a j.val)) (Fintype.equivFin _ (b j.val)) (x v)) =
      ∏ j ∈ S v, wickReplicaOperators w S x j v (a j) (b j) := by
    rw [← Finset.prod_coe_sort (S v) (fun j ↦ wickReplicaOperators w S x j v (a j) (b j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [wickWeightedSitePair_eq_centeredGram x (fun u ↦ w u j.val) v (hw v j.val)]
    simp only [wickReplicaOperators, j.property, ↓reduceIte, Matrix.sub_apply]
  have off : (∏ j ∈ (S v)ᶜ, wickDelta (a j) (b j)) =
      ∏ j ∈ (S v)ᶜ, wickReplicaOperators w S x j v (a j) (b j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hnot := Finset.mem_compl.mp hj
    simp [wickReplicaOperators, hnot, wickDelta, Matrix.one_apply, eq_comm]
  rw [act, off, mul_comm, Finset.prod_mul_prod_compl]

private theorem sum_replica_labels {E A : Type*} [Fintype E] [DecidableEq E] [Fintype A]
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

/-- The exact network integral thus computes a joint moment of the original
readout contractions, at an arbitrary fixed selection of replicas per site. -/
theorem wickReplicaNetwork_eq_prod_native (w : V → J → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (S : V → Finset J)
    (x : gaussianGraphSamples G D 2) :
    wickReplicaNetwork w S x = ∏ j, doubleContraction (wickReplicaOperators w S x j) := by
  classical
  let m := wickReplicaOperators w S x
  let f (j : J) (ab : (Edge G → Fin D) × (Edge G → Fin D)) : ℂ :=
    ∏ v, m j v (atSite v ab.1) (atSite v ab.2)
  calc
    _ = ∑ a : Edge G → J → Fin D, ∑ b : Edge G → J → Fin D,
          ∏ j, f j ((fun k ↦ a k j), (fun k ↦ b k j)) := by
      unfold wickReplicaNetwork
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      calc
        _ = ∏ v, ∏ j, m j v (atSite v fun k ↦ a k j) (atSite v fun k ↦ b k j) := by
          exact Finset.prod_congr rfl fun v _ ↦ wickReplicaSite_eq_prod_native w hw S x v _ _
        _ = _ := Finset.prod_comm
    _ = _ := sum_replica_labels f

theorem wickMixedNative_integrable (w : V → J → Fin 2 → ℝ) (hw : ∀ v j, ∑ s, w v j s = 1)
    (S : V → Finset J) :
    Integrable (fun x : gaussianGraphSamples G D 2 ↦
      (∏ j, doubleContraction (wickReplicaOperators w S x j)) /
        ((D : ℂ) ^ Fintype.card J) ^ Fintype.card (Edge G)) (gaussianGraphLaw G D 2) := by
  simp_rw [← wickReplicaNetwork_eq_prod_native w hw S]
  exact (wickReplicaNetwork_integrable w S).div_const _

/-- The normalized joint moment of the native contractions is a spin sum
over exactly the active permutations at each vertex. -/
theorem wickMixedNative_integral (hD : 0 < D) (w : V → J → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1)
    (S : V → Finset J) :
    (∫ x : gaussianGraphSamples G D 2,
      (∏ j, doubleContraction (wickReplicaOperators w S x j)) /
        ((D : ℂ) ^ Fintype.card J) ^ Fintype.card (Edge G) ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (S v),
        (∏ v, wickReplicaCoefficient (w v) (S v) (π v)) *
          ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
            (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) := by
  classical
  simp_rw [← wickReplicaNetwork_eq_prod_native w hw S]
  rw [integral_div, wickReplicaNetwork_integral, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [mul_div_assoc, ← wickGraphVirtualSum_eq_prod_bonds (G := G) D
    (fun v ↦ Equiv.Perm.ofSubtype (π v)), wickGraphVirtualSum_eq_prod_normalized_weights hD]

theorem wickMixedNativeFour_integral (hD : 0 < D) (w : V → Fin 4 → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (S : V → Finset (Fin 4)) :
    (∫ x : gaussianGraphSamples G D 2,
      (∏ j, doubleContraction (wickReplicaOperators w S x j)) /
        ((D : ℂ) ^ 4) ^ Fintype.card (Edge G) ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (S v),
        (∏ v, wickReplicaCoefficient (w v) (S v) (π v)) *
          ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
            (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) := by
  simpa only [Fintype.card_fin] using wickMixedNative_integral hD w hw S

theorem wickNativeFour_integral (hD : 0 < D) (q : ℝ) (h : V → Option (Fin 2))
    (S : V → Finset (Fin 4)) :
    (∫ x : gaussianGraphSamples G D 2,
      (∏ j, doubleContraction (wickReplicaOperators (fun v _ ↦ effectWeight q h v) S x j)) /
        ((D : ℂ) ^ 4) ^ Fintype.card (Edge G) ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (S v),
        (∏ v, wickReplicaCoefficient (fun _ ↦ effectWeight q h v) (S v) (π v)) *
          ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
            (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) :=
  wickMixedNativeFour_integral hD _ (fun v _ ↦ sum_effectWeight q h v) S

end PEPSProofs.ReadoutBorn

import PEPSProofs.AmplitudeFinitePowersBoundary

/-! Expand the exact pair covariance into swap fields, with their signs and normalization. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

theorem prod_selection (A : Finset V) (f g : V → ℂ) :
    (∏ v, if v ∈ A then f v else g v) = (∏ v ∈ A, f v) * ∏ v ∈ Aᶜ, g v := by
  simpa only [Finset.piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff] using
    Finset.prod_piecewise Finset.univ A f g

theorem prod_signed (A : Finset V) (n f g : V → ℂ) :
    (∏ v, if v ∈ A then (n v * f v - g v) / (n v + 1) else g v) =
      (∑ S ∈ A.powerset, (-1 : ℂ) ^ (A.card - S.card) * (∏ v ∈ S, n v) *
        ∏ v, if v ∈ S then f v else g v) / (∏ v ∈ A, (n v + 1)) := by
  rw [prod_selection, Finset.prod_div_distrib, div_mul_eq_mul_div]
  congr 1
  simp only [sub_eq_add_neg, Finset.prod_add, Finset.sum_mul, Finset.prod_neg, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hs := Finset.mem_powerset.mp hS
  have hd : Disjoint (A \ S) Aᶜ := disjoint_compl_right.mono_left Finset.sdiff_subset
  have hc : (A \ S) ∪ Aᶜ = Sᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    exact ⟨fun h ↦ h.elim And.right (fun h' h'' ↦ h' (hs h'')),
      fun h ↦ or_iff_not_imp_right.mpr fun hh ↦ ⟨not_not.mp hh, h⟩⟩
  rw [Finset.card_sdiff_of_subset hs, prod_selection, ← hc, Finset.prod_union hd]
  ring

abbrev siteSize (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :=
  Fintype.card (SiteIndex G D v)

def signedMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (A S : Finset V) : ℂ :=
  (-1 : ℂ) ^ (A.card - S.card) * ∏ v ∈ S, (siteSize G D v : ℂ)

theorem fixed_labels_swap (A : Finset V) (a b : ReplicaLabels G D) :
    (∏ v, meanReplica A A v (replicaAtSite v a) (replicaAtSite v b)) =
      (∑ S ∈ A.powerset, signedMultiplicity G D A S *
        ∏ v, swapProfile S v (replicaAtSite v a) (replicaAtSite v b)) /
          (∏ v ∈ A, (siteSize G D v + 1 : ℂ)) := by
  simp only [meanReplica_self, swapProfile, Matrix.of_apply]
  exact prod_signed A (fun v ↦ (siteSize G D v : ℂ))
    (fun v ↦ (1 : Matrix _ _ ℂ) (replicaAtSite v a) (replicaAtSite v b).swap)
    (fun v ↦ (1 : Matrix _ _ ℂ) (replicaAtSite v a) (replicaAtSite v b))

theorem replica_sum_swap (A : Finset V) :
    normalizedReplicaContraction (meanReplica (G := G) (D := D) A A) =
      (∑ S ∈ A.powerset, signedMultiplicity G D A S *
        normalizedReplicaContraction (swapProfile (G := G) (D := D) S)) /
          (∏ v ∈ A, (siteSize G D v + 1 : ℂ)) := by
  let F (S : Finset V) (a b : ReplicaLabels G D) :=
    signedMultiplicity G D A S * ∏ v, swapProfile S v (replicaAtSite v a) (replicaAtSite v b)
  have hs : (∑ a, ∑ b, ∑ S ∈ A.powerset, F S a b) = ∑ S ∈ A.powerset, ∑ a, ∑ b, F S a b := by
    rw [Finset.sum_comm (s := A.powerset)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp only [normalizedReplicaContraction, replicaContraction, fixed_labels_swap, ← Finset.sum_div,
    ← mul_div_assoc, Finset.mul_sum]
  rw [div_right_comm, hs]

omit [NeZero D] in
theorem site_sizes (S : Finset V) :
    (∏ v ∈ S, (siteSize G D v : ℂ)) =
      (D : ℂ) ^ (2 * (wickInteriorEdges G G S).card) * (D : ℂ) ^ supportBoundaryCount G S := by
  have hp := TNLean.PEPS.prod_incident_eq_prod_edge (G := G)
    (fun v _ ↦ if v ∈ S then (D : ℂ) else 1)
  have hterm (e : Edge G) :
      (if e.val.1 ∈ S then (D : ℂ) else 1) * (if e.val.2 ∈ S then (D : ℂ) else 1) =
        (if e ∈ wickInteriorEdges G G S then (D : ℂ) ^ 2 else 1) *
          (if e ∈ wickBoundaryEdges G S then (D : ℂ) else 1) := by
    by_cases hx : e.val.1 ∈ S <;> by_cases hy : e.val.2 ∈ S <;>
      simp [wickInteriorEdges, wickBoundaryEdges, hx, hy, e.property.2, sq]
  simp_rw [hterm] at hp
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, Finset.filter_univ_mem,
    Finset.filter_univ_mem, Finset.prod_const, Finset.prod_const, card_wickBoundaryEdges,
    ← pow_mul] at hp
  rw [← hp]
  simp only [siteSize, SiteIndex, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ite_pow, one_pow, ← Finset.prod_filter, Finset.filter_univ_mem]

def edgeCountWeight (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (S : Finset V) :=
  (D : ℝ) ^ (2 * (wickInteriorEdges G G S).card)

theorem signed_sum_boundary (A S : Finset V) :
    signedMultiplicity G D A S * normalizedReplicaContraction (swapProfile (G := G) (D := D) S) =
      Complex.ofReal ((-1 : ℝ) ^ (A.card - S.card) * edgeCountWeight G D S) := by
  rw [swapProfile_boundary, signedMultiplicity, site_sizes, inv_pow, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D))), mul_one]
  simp [edgeCountWeight]

theorem randomCoeff_second_transform (A : Finset V) :
    (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw G D 1) =
      patchCoeff (edgeCountWeight G D) A / ∏ v ∈ A, (siteSize G D v + 1 : ℝ) := by
  apply Complex.ofReal_injective
  rw [randomCoeff_second_replica, replica_sum_swap, Complex.ofReal_div, patchCoeff,
    Complex.ofReal_sum, Complex.ofReal_prod]
  simp only [signed_sum_boundary, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

end PEPSProofs.AmplitudeFinitePowers

import PEPSProofs.ReadoutWickGraph
import PEPSProofs.ReadoutWickSite

/-! Wick expansion of the native readout network with a specified support in each replica. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev ReplicaLabels (G : SimpleGraph V) [DecidableRel G.Adj] (J : Type*) (D : ℕ) :=
  Edge G → J → Fin D

/-- A summand before contracting virtual labels. Copies in `S` use the centered
site Gram and copies outside `S` have an identity insertion. -/
noncomputable def wickReplicaSite (w : J → Fin 2 → ℝ) (S : Finset J) (v : V)
    (a b : J → SiteIndex G D v) (x : gaussianGraphSiteSample G D 2 v) : ℂ := by
  classical
  exact (∏ j ∈ Sᶜ, wickDelta (a j) (b j)) * ∏ j : S,
    wickWeightedSitePair (w j.val) (Fintype.equivFin _ (a j.val)) (Fintype.equivFin _ (b j.val)) x

/-- Physical coefficient of the active copies, with the centering constraint. -/
noncomputable def wickReplicaCoefficient (w : J → Fin 2 → ℝ) (S : Finset J) (π : Equiv.Perm S) : ℂ :=
  if π.support = Finset.univ then (wickMixedPhysicalFactor (fun j : S ↦ w j.val) π : ℂ) else 0

omit [DecidableEq J] in
private theorem wickMatchingWeight_equiv {I K : Type*} [DecidableEq I] [DecidableEq K]
    (e : I ≃ K) (a b : J → I) (π : Equiv.Perm J) :
    wickMatchingWeight (e ∘ a) (e ∘ b) π = wickMatchingWeight a b π := by
  simp [wickMatchingWeight_eq_ite]

/-- The native site integral has the active Wick permutations extended by the
identity to all the inactive copies. -/
theorem wickReplicaSite_integral (w : J → Fin 2 → ℝ) (S : Finset J) (v : V)
    (a b : J → SiteIndex G D v) :
    (∫ x, wickReplicaSite w S v a b x ∂gaussianGraphSiteLaw G D 2 v) =
      ∑ π : Equiv.Perm S, wickReplicaCoefficient w S π *
        wickMatchingWeight a b (Equiv.Perm.ofSubtype π) := by
  classical
  unfold wickReplicaSite gaussianGraphSiteLaw
  rw [integral_const_mul, wickWeightedProduct_moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have he (t : J → SiteIndex G D v) :
      (fun j : S ↦ Fintype.equivFin _ (t j.val)) = Fintype.equivFin _ ∘ (fun j : S ↦ t j.val) := rfl
  rw [he a, he b, wickMatchingWeight_equiv, wickMatchingWeight_ofSubtype]
  unfold wickReplicaCoefficient
  split_ifs <;> ring

/-- Sum the joint replica network over the shared edges of the original graph. -/
noncomputable def wickReplicaNetwork (w : V → J → Fin 2 → ℝ) (S : V → Finset J)
    (x : gaussianGraphSamples G D 2) : ℂ :=
  ∑ a : ReplicaLabels G J D, ∑ b : ReplicaLabels G J D,
    ∏ v, wickReplicaSite (w v) (S v) v (fun j ↦ atSite v (fun e ↦ a e j))
      (fun j ↦ atSite v (fun e ↦ b e j)) (x v)

private theorem wickReplicaFixedLabels_integrable (w : V → J → Fin 2 → ℝ) (S : V → Finset J)
    (a b : ReplicaLabels G J D) :
    Integrable (fun x : gaussianGraphSamples G D 2 ↦
      ∏ v, wickReplicaSite (w v) (S v) v (fun j ↦ atSite v (fun e ↦ a e j))
        (fun j ↦ atSite v (fun e ↦ b e j)) (x v)) (gaussianGraphLaw G D 2) := by
  unfold gaussianGraphLaw
  apply Integrable.fintype_prod_dep
  intro v
  unfold wickReplicaSite gaussianGraphSiteLaw
  exact (wickWeightedProduct_integrable _ _ _).const_mul _

theorem wickReplicaNetwork_integrable (w : V → J → Fin 2 → ℝ) (S : V → Finset J) :
    Integrable (wickReplicaNetwork (G := G) (D := D) w S) (gaussianGraphLaw G D 2) := by
  unfold wickReplicaNetwork
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    wickReplicaFixedLabels_integrable w S a b

/-- Independence at the native vertices yields the joint Wick sum of the
prescribed replica supports and their edge weights. -/
theorem wickReplicaNetwork_integral (w : V → J → Fin 2 → ℝ) (S : V → Finset J) :
    (∫ x, wickReplicaNetwork (G := G) (D := D) w S x ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (S v), (∏ v, wickReplicaCoefficient (w v) (S v) (π v)) *
        ∏ e : Edge G, wickBondWeightSum D (Equiv.Perm.ofSubtype (π e.val.1))
          (Equiv.Perm.ofSubtype (π e.val.2)) := by
  classical
  let c (π : (v : V) → Equiv.Perm (S v)) := ∏ v, wickReplicaCoefficient (w v) (S v) (π v)
  let f (a b : ReplicaLabels G J D) (π : (v : V) → Equiv.Perm (S v)) :=
    ∏ v, wickMatchingWeight (fun j ↦ atSite v (fun e ↦ a e j))
      (fun j ↦ atSite v (fun e ↦ b e j)) (Equiv.Perm.ofSubtype (π v))
  have integrable_sum (a : ReplicaLabels G J D) :=
    integrable_finsetSum Finset.univ (fun b _ ↦ wickReplicaFixedLabels_integrable w S a b)
  unfold wickReplicaNetwork
  rw [integral_finsetSum _ (fun a _ ↦ integrable_sum a)]
  simp_rw [integral_finsetSum _ (fun b _ ↦ wickReplicaFixedLabels_integrable w S _ b)]
  simp_rw [gaussianGraphLaw, integral_fintype_prod_eq_prod, wickReplicaSite_integral,
    Fintype.prod_sum, Finset.prod_mul_distrib]
  change (∑ a : ReplicaLabels G J D, ∑ b : ReplicaLabels G J D, ∑ π, c π * f a b π) = _
  calc
    _ = ∑ a : ReplicaLabels G J D, ∑ π, ∑ b : ReplicaLabels G J D, c π * f a b π :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ π, ∑ a : ReplicaLabels G J D, ∑ b : ReplicaLabels G J D, c π * f a b π :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ ↦ congrArg (c π * ·)
        (wickGraphVirtualSum_eq_prod_bonds (G := G) D (fun v ↦ Equiv.Perm.ofSubtype (π v)))

end PEPSProofs.ReadoutBorn

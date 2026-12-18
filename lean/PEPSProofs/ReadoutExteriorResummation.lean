import PEPSProofs.ReadoutSeparatedContraction
import PEPSProofs.ReadoutComponentFibers

/-! Resumming the entire exterior of the closed root neighborhood yields
the product of the two independently truncated exterior contractions. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def exteriorDefect (M : SiteOperators G D) (B T : Finset V) : ReplicaOperators G D :=
  fun w ↦ if w ∈ T then replicaTensor (M w) (if w ∈ B then M w else 1) - 1 else 1

def truncateOperators (M : SiteOperators G D) (U : Finset V) : SiteOperators G D :=
  fun w ↦ if w ∈ U then M w else 1

private def exteriorFull (M : SiteOperators G D) (B X : Finset V) : ReplicaOperators G D :=
  fun w ↦ if w ∈ X then replicaTensor (M w) (if w ∈ B then M w else 1) else 1

private theorem product_exterior_expansion (f g : V → ℂ) (X : Finset V) :
    (∏ w : V, if w ∈ X then f w else g w) =
      ∑ T ∈ X.powerset, ∏ w : V, if w ∈ T then f w - g w else g w := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
  have h_split (T : Finset V) (hT : T ⊆ X) :
      (∏ w : V, if w ∈ T then f w - g w else g w) =
        ((∏ w ∈ T, (f w - g w)) * ∏ w ∈ X \ T, g w) * ∏ w ∈ Finset.univ \ X, g w := by
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
    have hSt : Finset.univ \ X ⊆ Finset.univ \ T := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_sdiff.mp hw).2 (hT h)⟩
    have hDiff : (Finset.univ \ T) \ (Finset.univ \ X) = X \ T := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      tauto
    rw [← Finset.prod_sdiff (f := g) hSt, hDiff]
    ac_rfl
  have h_rhs : (∑ T ∈ X.powerset, ∏ w : V, if w ∈ T then f w - g w else g w) =
      (∑ T ∈ X.powerset, (∏ w ∈ T, (f w - g w)) * ∏ w ∈ X \ T, g w) * ∏ w ∈ Finset.univ \ X, g w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun T hT ↦ h_split T (Finset.mem_powerset.mp hT)
  rw [h_rhs, ← Finset.prod_add]
  simp only [sub_add_cancel]

private theorem exteriorFull_expand (M : SiteOperators G D) (B X : Finset V) :
    normalizedReplicaContraction (exteriorFull M B X) =
      ∑ T ∈ X.powerset, normalizedReplicaContraction (exteriorDefect M B T) := by
  let f (x y : ReplicaLabels G D) (w : V) :=
    replicaTensor (M w) (if w ∈ B then M w else 1) (replicaAtSite w x) (replicaAtSite w y)
  let g (x y : ReplicaLabels G D) (w : V) :=
    (1 : Matrix (ReplicaIndex G D w) (ReplicaIndex G D w) ℂ) (replicaAtSite w x) (replicaAtSite w y)
  have h_defect (x y : ReplicaLabels G D) (T : Finset V) (w : V) :
      exteriorDefect M B T w (replicaAtSite w x) (replicaAtSite w y) =
        if w ∈ T then f x y w - g x y w else g x y w := by
    by_cases hw : w ∈ T <;> simp only [exteriorDefect, hw, ite_true, ite_false, Matrix.sub_apply, f, g]
  have h_full (x y : ReplicaLabels G D) (w : V) :
      exteriorFull M B X w (replicaAtSite w x) (replicaAtSite w y) =
        if w ∈ X then f x y w else g x y w := by
    by_cases hw : w ∈ X <;> simp only [exteriorFull, hw, ite_true, ite_false, f, g]
  let W (x y : ReplicaLabels G D) (T : Finset V) := ∏ w : V,
      if w ∈ T then f x y w - g x y w else g x y w
  have h_prod (x y : ReplicaLabels G D) :
      (∏ w, exteriorFull M B X w (replicaAtSite w x) (replicaAtSite w y)) = ∑ T ∈ X.powerset, W x y T := by
    simp only [h_full, W]
    exact product_exterior_expansion (f x y) (g x y) X
  simp only [normalizedReplicaContraction, ← Finset.sum_div, replicaContraction, h_defect, h_prod]
  congr 1
  change (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, ∑ T ∈ X.powerset, W x y T) =
    ∑ T ∈ X.powerset, ∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, W x y T
  calc
    _ = ∑ x : ReplicaLabels G D, ∑ T ∈ X.powerset, ∑ y : ReplicaLabels G D, W x y T :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableRel G.Adj] in
private theorem exterior_mem_disjoint (S : Finset V) : Disjoint S (componentExterior G S) :=
  Finset.disjoint_left.mpr fun w hw h_ext ↦ ((mem_componentExterior G S w).mp h_ext).1 hw

omit [DecidableRel G.Adj] in
private theorem exterior_no_incident_edge (S : Finset V) (w : V) (hw : w ∈ S)
    (e : IncidentEdge G w) : ¬edgeTouches (componentExterior G S) e.val := by
  intro h
  have ha := e.val.property.2
  rcases e.property with he | he <;> rcases h with hx | hx
  · exact ((mem_componentExterior G S _).mp hx).1 (he.symm ▸ hw)
  · exact ((mem_componentExterior G S _).mp hx).2 w hw (by simpa only [he] using ha)
  · exact ((mem_componentExterior G S _).mp hx).2 w hw (by simpa only [he] using ha.symm)
  · exact ((mem_componentExterior G S _).mp hx).1 (he.symm ▸ hw)

private theorem exteriorActivity_split (M : SiteOperators G D) (B S E : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) (hv : v ∈ S)
    (hE : E ⊆ componentExterior G S) :
    replicaActivity M B (S.erase v ∪ E) v K = fun w ↦
      if w ∈ S then replicaActivity M B (S.erase v) v K w else exteriorDefect M B E w := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [hv, replicaActivity]
  · by_cases hwS : w ∈ S
    · have hwE : w ∉ E := fun hwE ↦ Finset.disjoint_left.mp (exterior_mem_disjoint (G := G) S) hwS (hE hwE)
      simp [replicaActivity, hwS, hw, hwE]
    · simp [replicaActivity, Function.update_of_ne hw, exteriorDefect, hwS]

/-- A single active root component and the exterior part factor in the
normalized network. -/
private theorem normalizedReplicaActivity_factor (M : SiteOperators G D) (B S E : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) (hv : v ∈ S) (hD : D ≠ 0)
    (hE : E ⊆ componentExterior G S) :
    normalizedReplicaContraction (replicaActivity M B (S.erase v ∪ E) v K) =
      normalizedReplicaContraction (replicaActivity M B (S.erase v) v K) *
        normalizedReplicaContraction (exteriorDefect M B E) := by
  rw [exteriorActivity_split M B S E v K hv hE]
  apply normalizedReplicaContraction_factor _ _ S E hD
  · exact (exterior_mem_disjoint (G := G) S).mono_right hE
  · intro w hw
    have hwv : w ≠ v := fun eq ↦ hw (eq.symm ▸ hv)
    simp [replicaActivity, Function.update_of_ne hwv, hw]
  · intro w hw
    simp [exteriorDefect, hw]
  · intro w hw e he
    exact exterior_no_incident_edge S w hw e (he.elim (fun h ↦ Or.inl (hE h)) (fun h ↦ Or.inr (hE h)))

private theorem exteriorFull_tensor (M : SiteOperators G D) (B X : Finset V) :
    exteriorFull M B X = fun w ↦ replicaTensor (truncateOperators M X w) (truncateOperators M (B ∩ X) w) := by
  funext w
  by_cases hx : w ∈ X <;>
    simp [truncateOperators, exteriorFull, hx, Finset.mem_inter, replicaTensor_one]

/-- The exact resummed comparison with a single root component. The two
ordinary exterior factors use the full and ball active sets respectively. -/
theorem normalizedReplicaFull_resum (M : SiteOperators G D) (B : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) (hD : D ≠ 0) :
    normalizedReplicaContraction (replicaFull M B v K) =
      ∑ S ∈ exteriorRootComponents G B v,
        normalizedReplicaContraction (replicaActivity M B (S.erase v) v K) *
          ((doubleContraction (truncateOperators M (componentExterior G S)) /
            (D : ℂ) ^ Fintype.card (Edge G)) *
          (doubleContraction (truncateOperators M (B ∩ componentExterior G S)) /
            (D : ℂ) ^ Fintype.card (Edge G))) := by
  have h_expand (Y : ReplicaOperators G D) := show normalizedReplicaContraction Y =
      replicaContraction Y / ((D : ℂ) ^ Fintype.card (Edge G)) ^ 2 from rfl
  rw [h_expand, replicaFull_sum_exterior_activity, Finset.sum_div]
  simp only [← h_expand]
  rw [sum_by_exteriorRootComponent G B v (fun T ↦ normalizedReplicaContraction (replicaActivity M B T v K))]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hv := ((mem_exteriorRootComponents G B v S).mp hS).1
  have h_sum : (∑ E ∈ (componentExterior G S).powerset,
      normalizedReplicaContraction (replicaActivity M B (S.erase v ∪ E) v K)) =
      normalizedReplicaContraction (replicaActivity M B (S.erase v) v K) *
        ∑ E ∈ (componentExterior G S).powerset, normalizedReplicaContraction (exteriorDefect M B E) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    exact normalizedReplicaActivity_factor M B S E v K hv hD (Finset.mem_powerset.mp hE)
  rw [h_sum, ← exteriorFull_expand, exteriorFull_tensor, normalizedReplicaContraction_tensor]

end PEPSProofs.ReadoutBorn

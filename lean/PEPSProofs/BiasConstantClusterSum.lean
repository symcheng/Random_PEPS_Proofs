import PEPSProofs.BiasConstantClusterSwap

/-! Grouping by the component of the first hole in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : Ports G) (r : ℂ) (x : V → Sample ReplicaIndex)

def clusterWeight (A : Finset V) (v w : V) (K : Finset V) : ℂ :=
  ∑ a ∈ (labels G A).filter (fun a ↦ cluster v a = K),
    ∏ u ∈ A, doubleGram P {v,w} r a u (x u)

theorem clusterWeight_zero (hi : P.Incident) {A K : Finset V} (hK : K ⊆ A) (v w : V)
    (h : ¬(v ∈ K ∧ w ∈ K)) : clusterWeight P r x A v w K = 0 := by
  by_cases hv : v ∈ K
  · exact cluster_sum_zero P hi r x A K v w hv (fun hw ↦ h ⟨hv, hw⟩) hK
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    exact False.elim (hv ((Finset.mem_filter.mp ha).2 ▸ self_mem_cluster v a))

theorem sum_by_cluster (hi : P.Incident) (U : Finset V) (v w : V) (hv : v ∉ U) (hw : w ∉ U) :
    let A := insert v (insert w U)
    (∑ a ∈ labels G A, ∏ u ∈ A, doubleGram P {v,w} r a u (x u)) =
      ∑ B ∈ U.powerset, clusterWeight P r x A v w (insert v (insert w B)) := by
  intro A
  have hm (a) (ha : a ∈ labels G A) : cluster v a ∈ A.powerset :=
    Finset.mem_powerset.mpr (cluster_subset (mem_labels.mp ha) (by simp [A]))
  let f := fun B : Finset V ↦ insert v (insert w B)
  have hinj : Set.InjOn f U.powerset := by
    have h (B) (hb : B ∈ U.powerset) : f B ∩ U = B := by
      dsimp only [f]
      rw [Finset.insert_inter_of_notMem hv,
        Finset.insert_inter_of_notMem hw, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hb)]
    intro B hb C hc he
    rw [← h B hb, ← h C hc, he]
  have hs : U.powerset.image f ⊆ A.powerset := by
    intro K hk
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_powerset.mpr
      (Finset.insert_subset_insert v (Finset.insert_subset_insert w (Finset.mem_powerset.mp hb)))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  symm
  refine (Finset.sum_image (f := clusterWeight P r x A v w) hinj).symm.trans ?_
  refine Finset.sum_subset_zero_on_sdiff hs ?_ (fun _ _ ↦ rfl)
  intro K hk
  obtain ⟨hsu, hne⟩ := Finset.mem_sdiff.mp hk
  have hK := Finset.mem_powerset.mp hsu
  apply clusterWeight_zero P r x hi hK v w
  rintro ⟨h₁,h₂⟩
  apply hne
  refine Finset.mem_image.mpr ⟨K ∩ U, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
  ext i
  simp only [f, Finset.mem_insert, Finset.mem_inter]
  exact ⟨by rintro (rfl | rfl | h); exact h₁; exact h₂; exact h.1,
    fun h ↦ by have ht := hK h; simp only [A, Finset.mem_insert] at ht; tauto⟩

end PEPSProofs.BiasConstant

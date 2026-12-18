import PEPSProofs.BiasConstantActiveLabels

/-! Cancellation of separated holes in the proof of `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A K : Finset V}

/-- Take the other copy on the sites and internal edges of `K`. -/
private def swapPart (K : Finset V) (a b : SingleConfig V) : SingleConfig V :=
  (fun u ↦ if u ∈ K then b.1 u else a.1 u,
   fun e ↦ if e ∈ K.sym2 then b.2 e else a.2 e)

private def swapCluster (K : Finset V) (a : DoubleConfig V) : DoubleConfig V :=
  (swapPart K a.1 a.2, swapPart K a.2 a.1)

private theorem swapCluster_twice (K : Finset V) (a : DoubleConfig V) :
    swapCluster K (swapCluster K a) = a := by
  apply Prod.ext <;> apply Prod.ext <;> funext i <;>
    simp only [swapCluster, swapPart] <;> split <;> rfl

variable [Fintype V]

private theorem swapCluster_marks (K : Finset V) (a : DoubleConfig V) :
    doubleMarks (swapCluster K a) = doubleMarks a := by
  ext e
  by_cases he : e ∈ K.sym2 <;>
    simp [doubleMarks, swapCluster, swapPart, he, or_comm, -Finset.mem_sym2_iff]

private theorem swapCluster_mem (hK : K ⊆ A) (v : V) (a : DoubleConfig V)
    (ha : a ∈ (labels G A).filter (fun a ↦ cluster v a = K)) :
    swapCluster K a ∈ (labels G A).filter (fun a ↦ cluster v a = K) := by
  obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
  have h := mem_labels.mp ha
  refine Finset.mem_filter.mpr ⟨mem_labels.mpr ⟨?_, ?_⟩,
    (cluster_congr v (swapCluster_marks K a)).trans hc⟩
  · intro u hu
    have hu' : u ∉ K := fun hk ↦ hu (hK hk)
    simpa only [swapCluster, swapPart, ite_eq_right hu'] using h.site u hu
  · rw [swapCluster_marks]
    exact h.edge

variable (P : Ports G) (hi : P.Incident)

include hi in
omit [Fintype V] in
private theorem copyGram_swapPart (u : V) (a b : SingleConfig V)
    (hc : ∀ z, u ∈ K → z ∉ K → a.2 s(u,z) = b.2 s(u,z))
    (r : ℂ) (x : Sample ReplicaIndex) :
    copyGram P r (swapPart K a b) u x = copyGram P r (if u ∈ K then b else a) u x := by
  have he (d : Fin 4) :
      (swapPart K a b).2 (P.edge u d) = (if u ∈ K then b else a).2 (P.edge u d) := by
    obtain ⟨z, hz⟩ := hi u d
    rw [hz]
    by_cases hu : u ∈ K
    · by_cases hk : z ∈ K
      · simp [swapPart, hu, hk]
      · simpa [swapPart, hu, hk] using hc z hu hk
    · simp [swapPart, hu]
  simp only [copyGram, copyIndex, he]
  by_cases hu : u ∈ K <;> simp [swapPart, hu]

include hi in
private theorem doubleGram_swapCluster {v w : V} (hv : v ∈ K) (hw : w ∉ K)
    {a : DoubleConfig V} (hk : cluster v a = K) (u : V) (r : ℂ) (x : Sample ReplicaIndex) :
    doubleGram P {v,w} r (swapCluster K a) u x =
      (if u = v then -1 else 1) * doubleGram P {v,w} r a u x := by
  have hc (z : V) (hu : u ∈ K) (hz : z ∉ K) : a.1.2 s(u,z) = a.2.2 s(u,z) := by
    have hn : s(u,z) ∉ doubleMarks a := by
      intro he
      apply hz
      rw [← hk] at hu ⊢
      exact cluster_closed hu he
    obtain ⟨h₁, h₂⟩ := unmarked_iff.mp hn
    exact h₁.trans h₂.symm
  simp only [doubleGram, swapCluster, copyGram_swapPart P hi u a.1 a.2 hc,
    copyGram_swapPart P hi u a.2 a.1 (fun z hu hz ↦ (hc z hu hz).symm)]
  by_cases huv : u = v
  · subst u
    simp [hv, mul_comm]
  by_cases hu : u ∈ K
  · have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
    simp [hu, huv, huw, mul_comm]
  · simp [hu, huv]

include hi in
/-- If the marked component of `v` misses `w`, swapping both copies on that
component negates the product while permuting the same finite set of labels. -/
theorem cluster_sum_zero (r : ℂ) (x : V → Sample ReplicaIndex) (A K : Finset V)
    (v w : V) (hv : v ∈ K) (hw : w ∉ K) (hK : K ⊆ A) :
    (∑ a ∈ (labels G A).filter (fun a ↦ cluster v a = K),
      ∏ u ∈ A, doubleGram P {v,w} r a u (x u)) = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  have hm := swapCluster_mem (G := G) hK v
  have ht := fun a (_ : a ∈ (labels G A).filter (fun a ↦ cluster v a = K)) ↦
    swapCluster_twice K a
  refine Finset.sum_nbij' (swapCluster K) (swapCluster K) hm hm ht ht ?_
  intro a ha
  have hk := (Finset.mem_filter.mp ha).2
  simp only [doubleGram_swapCluster P hi hv hw hk, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq_of_mem' A v (fun _ ↦ (-1 : ℂ)) (hK hv)]
  simp

end PEPSProofs.BiasConstant

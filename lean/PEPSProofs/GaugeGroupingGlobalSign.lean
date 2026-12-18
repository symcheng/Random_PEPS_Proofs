import PEPSProofs.GaugeGroupingCoarseRecords
import PEPSProofs.GaugeGroupingDisjointRecords

/-! Combining the local Gram comparisons with the real grouped sign. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace PEPSProofs.GaugeGrouping

variable {V X J : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem installRegionRecords_eq_of_internal {n : ℕ} (R : Fin n → Finset V)
    (K : Edge Γ → Matrix X X ℂ) (U : Fin n → J → Edge Γ → Matrix X X ℂ)
    (j : Fin n → J) (e : Edge Γ) (target : Matrix X X ℂ)
    (hlocal : ∀ i, e.1.1 ∈ R i → e.1.2 ∈ R i → U i (j i) e = target)
    (hbase : (∀ i, ¬(e.1.1 ∈ R i ∧ e.1.2 ∈ R i)) → K e = target) :
    installRegionRecords R K U j e = target := by
  induction n with
  | zero =>
    exact hbase fun i ↦ Fin.elim0 i
  | succ n ih =>
    by_cases he : e.1.1 ∈ R 0 ∧ e.1.2 ∈ R 0
    · change (if e.1.1 ∈ R 0 ∧ e.1.2 ∈ R 0 then U 0 (j 0) e else
        installRegionRecords (Fin.tail R) K (Fin.tail U) (Fin.tail j) e) = target
      rw [ite_eq_left he]
      exact hlocal 0 he.1 he.2
    · change (if e.1.1 ∈ R 0 ∧ e.1.2 ∈ R 0 then U 0 (j 0) e else
        installRegionRecords (Fin.tail R) K (Fin.tail U) (Fin.tail j) e) = target
      rw [ite_eq_right he]
      exact ih (Fin.tail R) (Fin.tail U) (Fin.tail j)
        (fun i ↦ hlocal i.succ) (fun he' ↦ hbase (fun i ↦ Fin.cases he he' i))

omit [Fintype V] [DecidableRel Γ.Adj] in
private noncomputable def finsetRecordEquiv {I : Type*} [Fintype I] (b : I ↪ Edge Γ) :
    I ≃ (Finset.univ.map b : Finset (Edge Γ)) :=
  Equiv.ofBijective (fun i ↦ ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ b.injective (congrArg Subtype.val h), fun e ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp e.property
      exact ⟨i, Subtype.ext hi⟩⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
private def rectangleRecordEmbedding {n k : ℕ} (b : Fin n × Fin k ↪ Edge Γ) (i : Fin n) :
    Fin k ↪ Edge Γ := ⟨fun u ↦ b (i, u), fun _ _ h ↦ congrArg Prod.snd (b.injective h)⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- One label for each globally selected bond, reindexed by rectangle and cut wire. -/
private noncomputable def rectangleRecordLabels {n k : ℕ} (b : Fin n × Fin k ↪ Edge Γ) :
    (((e : Finset.univ.map b) → X)) ≃ (Fin n → Fin k → X) where
  toFun labels i u := labels (finsetRecordEquiv b (i, u))
  invFun labels e := labels ((finsetRecordEquiv b).symm e).1 ((finsetRecordEquiv b).symm e).2
  left_inv labels := by
    funext e
    change labels (finsetRecordEquiv b ((finsetRecordEquiv b).symm e)) = labels e
    rw [Equiv.apply_symm_apply]
  right_inv labels := by
    funext i u
    change labels ((finsetRecordEquiv b).symm (finsetRecordEquiv b (i, u))).1
      ((finsetRecordEquiv b).symm (finsetRecordEquiv b (i, u))).2 = labels i u
    rw [Equiv.symm_apply_apply]

/-- Resolve a finite indexed list of distinct cut bonds. -/
noncomputable def wireRecordProjectors {k : ℕ} (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (labels : Fin k → X) : Edge Γ → Matrix X X ℂ :=
  selectedGaugeProjectors G (Finset.univ.map b) (labels ∘ (finsetRecordEquiv b).symm)

/-- Resolve the selected cut bonds in one rectangle of a family. -/
noncomputable def rectangleRecordProjectors {n k : ℕ} (b : Fin n × Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (i : Fin n) (labels : Fin k → X) : Edge Γ → Matrix X X ℂ :=
  wireRecordProjectors (rectangleRecordEmbedding b i) G labels

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The projectors depend only on the ordered edges in this rectangle. -/
theorem rectangleRecordProjectors_eq_wire {n k : ℕ} {b : Fin n × Fin k ↪ Edge Γ}
    {i : Fin n} {wire : Fin k ↪ Edge Γ} (h : ∀ u, b (i, u) = wire u)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (labels : Fin k → X) :
    rectangleRecordProjectors b G i labels = wireRecordProjectors wire G labels := by
  have hw : rectangleRecordEmbedding b i = wire := Function.Embedding.ext h
  rw [rectangleRecordProjectors, hw]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem installRectangleRecords_eq {n k : ℕ} (R : Fin n → Finset V)
    (hdis : Pairwise fun i j ↦ Disjoint (R i) (R j)) (b : Fin n × Fin k ↪ Edge Γ)
    (hb : ∀ i u, (b (i,u)).1.1 ∈ R i ∧ (b (i,u)).1.2 ∈ R i)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (labels : (e : Finset.univ.map b) → X) :
    installRegionRecords R (fun _ ↦ 1) (rectangleRecordProjectors b G)
      (rectangleRecordLabels b labels) = selectedGaugeProjectors G (Finset.univ.map b) labels := by
  funext e
  apply installRegionRecords_eq_of_internal
  · intro i ha hc
    by_cases he : e ∈ Finset.univ.map b
    · obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_map.mp he
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) (hb j u).1 ha
      subst j
      have hloc : b (i,u) ∈ Finset.univ.map (rectangleRecordEmbedding b i) :=
        Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
      have hu : (⟨b (i,u), hloc⟩ : Finset.univ.map (rectangleRecordEmbedding b i)) =
          finsetRecordEquiv (rectangleRecordEmbedding b i) u := rfl
      unfold rectangleRecordProjectors wireRecordProjectors selectedGaugeProjectors
      rw [dite_eq_left hloc, dite_eq_left he]
      simp only [Function.comp_apply, hu, Equiv.symm_apply_apply]
      rfl
    · have hloc : e ∉ Finset.univ.map (rectangleRecordEmbedding b i) := by
        intro hx
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
        exact he (Finset.mem_map.mpr ⟨(i,u), Finset.mem_univ _, hu⟩)
      simp [rectangleRecordProjectors, wireRecordProjectors, selectedGaugeProjectors, hloc, he]
  · intro hnone
    have he : e ∉ Finset.univ.map b := by
      intro hex
      obtain ⟨⟨i,u⟩, _, rfl⟩ := Finset.mem_map.mp hex
      exact hnone i (hb i u)
    simp [selectedGaugeProjectors, he]

/-- The absolute real grouped weights sum to at least `2^n` times the squared norm,
given a two-fold Gram comparison on each of `n` disjoint regions. The selected
bonds can be any subset of the bonds crossing the partition. -/
theorem nativeGaugeAbsoluteSum_ge_pow_of_regions {P : V → Type*} [∀ v, Fintype (P v)]
    {n k : ℕ} (R : Fin n → Finset V) (hdis : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (b : Fin n × Fin k ↪ Edge Γ) (hb : ∀ i u, (b (i,u)).1.1 ∈ R i ∧ (b (i,u)).1.2 ∈ R i)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (T : Finset (Edge Γ)) (hT : Finset.univ.map b ⊆ T)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (hgram : ∀ i, (2 : ℂ) • ((regionalPhysicalMatrix (R i) (fun _ ↦ 1) A)ᴴ *
        regionalPhysicalMatrix (R i) (fun _ ↦ 1) A) ≤
      ∑ j, (regionalPhysicalMatrix (R i) (rectangleRecordProjectors b G i j) A)ᴴ *
        regionalPhysicalMatrix (R i) (rectangleRecordProjectors b G i j) A) :
    (2 : ℝ) ^ n * (∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (fun _ ↦ 1) A σ‖ ^ 2) ≤
      ∑ j : (e : T) → X, ∑ j' : (e : T) → X,
        |(groupedWeight (nativeGaugeAmplitude G T A) j j').re| := by
  classical
  have hdisjoint := graphNormSq_mul_pow_le_disjoint_records R hdis (rectangleRecordProjectors b G) A hgram
  rw [← (rectangleRecordLabels b).sum_comp (fun j ↦ ∑ σ : (v : V) → P v,
    ‖graphInsertedBondNetwork (installRegionRecords R (fun _ ↦ 1)
      (rectangleRecordProjectors b G) j) A σ‖ ^ 2)] at hdisjoint
  simp_rw [installRectangleRecords_eq R hdis b hb G] at hdisjoint
  exact hdisjoint.trans (nativeGaugeNormSq_le_absoluteSum G hT A)

/-- The real grouped weights sum to the native squared norm. -/
theorem nativeGaugeRealWeight_sum {P : V → Type*} [∀ v, Fintype (P v)]
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (T : Finset (Edge Γ))
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    (∑ j : (e : T) → X, ∑ j' : (e : T) → X,
        (groupedWeight (nativeGaugeAmplitude G T A) j j').re) =
      ∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (fun _ ↦ 1) A σ‖ ^ 2 := by
  classical
  have hsum (σ : (v : V) → P v) :
      (∑ j : (e : T) → X, nativeGaugeAmplitude G T A j σ) =
        graphInsertedBondNetwork (fun _ ↦ 1) A σ := by
    let labels : (e : (∅ : Finset (Edge Γ))) → X := fun e ↦ (Finset.notMem_empty e.val e.property).elim
    have h := nativeGaugeAmplitude_sum_fiber G (Finset.empty_subset T) A labels σ
    simp only [Subsingleton.elim _ labels, ite_true] at h
    have hempty : selectedGaugeProjectors G ∅ labels = fun _ ↦ 1 := by
      funext e
      simp [selectedGaugeProjectors]
    simpa only [nativeGaugeAmplitude, hempty] using h
  have hr := recordedNormSq_eq_sum (nativeGaugeAmplitude G T A) (fun _ ↦ ())
  simp only [ite_true] at hr
  rw [← hr]
  simp [recordedNormSq, hsum]

/-- The actual real average sign is at most `2⁻ⁿ` under the `n` disjoint
rectangle Gram comparisons, using the same full set of gauge labels in both sums. -/
theorem nativeGaugeRealSign_le_inv_pow_of_regions {P : V → Type*} [∀ v, Fintype (P v)]
    {n k : ℕ} (R : Fin n → Finset V) (hdis : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (b : Fin n × Fin k ↪ Edge Γ) (hb : ∀ i u, (b (i,u)).1.1 ∈ R i ∧ (b (i,u)).1.2 ∈ R i)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (T : Finset (Edge Γ)) (hT : Finset.univ.map b ⊆ T)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (hgram : ∀ i, (2 : ℂ) • ((regionalPhysicalMatrix (R i) (fun _ ↦ 1) A)ᴴ *
        regionalPhysicalMatrix (R i) (fun _ ↦ 1) A) ≤
      ∑ j, (regionalPhysicalMatrix (R i) (rectangleRecordProjectors b G i j) A)ᴴ *
        regionalPhysicalMatrix (R i) (rectangleRecordProjectors b G i j) A) :
    (∑ j : (e : T) → X, ∑ j' : (e : T) → X,
      (groupedWeight (nativeGaugeAmplitude G T A) j j').re) /
      (∑ j : (e : T) → X, ∑ j' : (e : T) → X,
        |(groupedWeight (nativeGaugeAmplitude G T A) j j').re|) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  classical
  rw [nativeGaugeRealWeight_sum]
  let W := ∑ j : (e : T) → X, ∑ j' : (e : T) → X,
    |(groupedWeight (nativeGaugeAmplitude G T A) j j').re|
  change _ / W ≤ _
  have h := nativeGaugeAbsoluteSum_ge_pow_of_regions R hdis b hb G T hT A hgram
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  rcases hW.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact inv_nonneg.mpr hpow.le
  · apply (div_le_iff₀ hpos).2
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hpow).2
    exact (mul_comm _ _).trans_le h

end PEPSProofs.GaugeGrouping

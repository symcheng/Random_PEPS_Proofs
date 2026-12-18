import PEPSProofs.BiasConstantActiveLabels

/-! The background factors in `bias:eq:markedidentity` force all labels
outside the active set to vanish. Their surviving weight is one. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} {G : SimpleGraph V} (P : Ports G)

private theorem copyGram_background (a : SingleConfig V) (u : V) (x : Sample ReplicaIndex) :
    copyGram P 0 a u x =
      if a.1 u = 0 ∧ ∀ d, a.2 (P.edge u d) = 0 then 1 else 0 := by
  have hz : copyIndex P a u Prod.fst = 0 ∧ copyIndex P a u Prod.snd = 0 ↔
      a.1 u = 0 ∧ ∀ d, a.2 (P.edge u d) = 0 := by
    constructor
    · rintro ⟨hf, hs⟩
      simp [copyIndex, Prod.ext_iff] at hf hs
      refine ⟨hf.1, fun d ↦ ?_⟩
      fin_cases d <;> apply Prod.ext <;> simp_all
    · rintro ⟨hu, hd⟩
      simp [copyIndex, hu, hd, Prod.ext_iff]
  simp only [← hz]
  by_cases hf : copyIndex P a u Prod.fst = 0
  · by_cases hs : copyIndex P a u Prod.snd = 0 <;> simp [copyGram, copyAmp, hf, hs]
  · simp [copyGram, copyAmp, hf]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem labels_subset (A : Finset V) :
    labels G A ⊆ singleConfigs G ×ˢ singleConfigs G := by
  intro a ha
  have hzero : ∀ e, e ∉ G.edgeFinset → a.1.2 e = 0 ∧ a.2.2 e = 0 := by
    intro e
    refine Sym2.inductionOn e fun u w he ↦ unmarked_iff.mp (fun hm ↦ he ?_)
    exact mem_edgeFinset.mpr (((mem_labels.mp ha).edge u w hm).1)
  exact Finset.mem_product.mpr ⟨(mem_singleConfigs G _).mpr fun e he ↦ (hzero e he).1,
    (mem_singleConfigs G _).mpr fun e he ↦ (hzero e he).2⟩

private theorem valid_of_nonzero {r : ℂ} {x : V → Sample ReplicaIndex}
    {A H : Finset V} (hH : H ⊆ A) {a : DoubleConfig V}
    (ha : a ∈ singleConfigs G ×ˢ singleConfigs G)
    (hne : (∏ u, doubleGram P H (if u ∈ A then r else 0) a u (x u)) ≠ 0) :
    Valid G A a := by
  have hz (u : V) (hu : u ∉ A) :
      (a.1.1 u = 0 ∧ ∀ d, a.1.2 (P.edge u d) = 0) ∧
      (a.2.1 u = 0 ∧ ∀ d, a.2.2 (P.edge u d) = 0) := by
    have huH : u ∉ H := fun h ↦ hu (hH h)
    have h := Finset.prod_ne_zero_iff.mp hne u (Finset.mem_univ u)
    rw [ite_eq_right hu, doubleGram, ite_eq_right huH, mul_ne_zero_iff] at h
    simpa [copyGram_background] using h
  refine ⟨fun u hu ↦ ⟨(hz u hu).1.1, (hz u hu).2.1⟩, ?_⟩
  intro u w hm
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ha
  have hadj : G.Adj u w := by
    by_contra hn
    have he : s(u,w) ∉ G.edgeFinset := fun h ↦ hn (mem_edgeFinset.mp h)
    exact unmarked_iff.mpr ⟨(mem_singleConfigs G _).mp h₁ _ he,
      (mem_singleConfigs G _).mp h₂ _ he⟩ hm
  have active (i j : V) (hij : G.Adj i j) (h : s(i,j) ∈ doubleMarks a) : i ∈ A := by
    by_contra hi
    obtain ⟨d, hd⟩ := P.covers i j hij
    rw [← hd] at h
    exact unmarked_iff.mpr ⟨(hz i hi).1.2 d, (hz i hi).2.2 d⟩ h
  exact ⟨hadj, active u w hadj hm, active w u hadj.symm (by rw [Sym2.eq_swap]; exact hm)⟩

/-- In the two-copy expansion of `bias:eq:markedidentity`, the sites outside
`A` contribute only their all-zero labels, each with weight one. -/
theorem sum_active (hi : P.Incident) (r : ℂ) (x : V → Sample ReplicaIndex)
    (A H : Finset V) (hH : H ⊆ A) :
    (∑ a ∈ singleConfigs G ×ˢ singleConfigs G,
      ∏ u, doubleGram P H (if u ∈ A then r else 0) a u (x u)) =
      ∑ a ∈ labels G A, ∏ u ∈ A, doubleGram P H r a u (x u) := by
  symm
  refine Finset.sum_subset_zero_on_sdiff (labels_subset A) ?_ ?_
  · intro a ha
    obtain ⟨hpair, hn⟩ := Finset.mem_sdiff.mp ha
    by_contra h
    exact hn (mem_labels.mpr (valid_of_nonzero P hH hpair h))
  intro a ha
  have hv := mem_labels.mp ha
  refine Finset.prod_subset_one_on_sdiff A.subset_univ ?_ ?_
  · intro u hu
    have hout := (Finset.mem_sdiff.mp hu).2
    have huH : u ∉ H := fun h ↦ hout (hH h)
    have he (d : Fin 4) : a.1.2 (P.edge u d) = 0 ∧ a.2.2 (P.edge u d) = 0 := by
      obtain ⟨w, hw⟩ := hi u d
      rw [hw]
      exact unmarked_iff.mp fun hm ↦ hout (hv.edge u w hm).2.1
    obtain ⟨h₁, h₂⟩ := hv.site u hout
    simp [doubleGram, hout, huH, copyGram_background, h₁, h₂, fun d ↦ (he d).1,
      fun d ↦ (he d).2]
  · intro u hu
    rw [ite_eq_left hu]

end PEPSProofs.BiasConstant

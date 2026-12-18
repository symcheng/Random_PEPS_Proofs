import PEPSProofs.BiasConstantCluster

/-! Pasting two configurations with forced zero crossing edges in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [DecidableEq V]

def pasteCopy (K : Finset V) (b : SingleConfig ↥(K : Set V)) (c : SingleConfig V) :
    SingleConfig V := by
  classical
  exact (fun u ↦ if h : u ∈ K then b.1 ⟨u, h⟩ else c.1 u,
    fun e ↦ if h : ∀ u ∈ e, u ∈ K then b.2 (Sym2.pmap (fun u hu ↦ ⟨u, hu⟩) e h)
      else if ∀ u ∈ e, u ∉ K then c.2 e else 0)

def paste (K : Finset V) (b : DoubleConfig ↥(K : Set V)) (c : DoubleConfig V) : DoubleConfig V :=
  (pasteCopy K b.1 c.1, pasteCopy K b.2 c.2)

def outside (K : Finset V) (a : DoubleConfig V) : DoubleConfig V :=
  paste K 0 a

variable {K : Finset V} {u w : V} (b : SingleConfig ↥(K : Set V)) (c : SingleConfig V)

theorem paste_in (hu : u ∈ K) (hw : w ∈ K) :
    (pasteCopy K b c).2 s(u,w) = b.2 s(⟨u,hu⟩,⟨w,hw⟩) := by
  have h : ∀ x ∈ s(u,w), x ∈ K := Sym2.forall_mem_pair.mpr ⟨hu,hw⟩
  simp only [pasteCopy, dite_eq_left h]
  rfl

theorem paste_out (hu : u ∉ K) (hw : w ∉ K) :
    (pasteCopy K b c).2 s(u,w) = c.2 s(u,w) := by
  have hn : ¬∀ x ∈ s(u,w), x ∈ K := fun h ↦ hu (h u (Sym2.mem_mk_left _ _))
  have h : ∀ x ∈ s(u,w), x ∉ K := Sym2.forall_mem_pair.mpr ⟨hu,hw⟩
  simp only [pasteCopy, dite_eq_right hn, ite_eq_left h]

theorem paste_cross (hu : u ∈ K) (hw : w ∉ K) :
    (pasteCopy K b c).2 s(u,w) = 0 := by
  have hn : ¬∀ x ∈ s(u,w), x ∈ K := fun h ↦ hw (h w (Sym2.mem_mk_right _ _))
  have hm : ¬∀ x ∈ s(u,w), x ∉ K := fun h ↦ h u (Sym2.mem_mk_left _ _) hu
  simp only [pasteCopy, dite_eq_right hn, ite_eq_right hm]

theorem restrict_pasteCopy : restrictCopy K (pasteCopy K b c) = b := by
  apply Prod.ext
  · funext z
    simp [restrictCopy, pasteCopy]
  · funext e
    obtain ⟨i,j⟩ := e
    exact paste_in b c i.property j.property

theorem paste_recover (K : Finset V)
    (hcut : ∀ u ∈ K, ∀ w ∉ K, c.2 s(u,w) = 0) :
    pasteCopy K (restrictCopy K c) (pasteCopy K 0 c) = c := by
  apply Prod.ext
  · funext z
    by_cases h : z ∈ K <;> simp [pasteCopy, restrictCopy, h]
  · funext e
    refine Sym2.inductionOn e ?_
    intro i j
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
    · exact paste_in _ _ hi hj
    · rw [paste_cross _ _ hi hj, hcut i hi j hj]
    · rw [show s(i,j) = s(j,i) from Sym2.eq_swap, paste_cross _ _ hj hi, hcut j hj i hi]
    · rw [paste_out _ _ hi hj, paste_out _ _ hi hj]

theorem paste_drop (hz : ∀ u ∈ K, c.1 u = 0) (he : ∀ u ∈ K, ∀ w, c.2 s(u,w) = 0) :
    pasteCopy K 0 (pasteCopy K b c) = c := by
  apply Prod.ext
  · funext z
    by_cases h : z ∈ K
    · simp [pasteCopy, h, hz z h]
    · simp [pasteCopy, h]
  · funext e
    refine Sym2.inductionOn e ?_
    intro i j
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
    · rw [paste_in _ _ hi hj, he i hi j]; rfl
    · rw [paste_cross _ _ hi hj, he i hi j]
    · rw [Sym2.eq_swap, paste_cross _ _ hj hi, he j hj i]
    · rw [paste_out _ _ hi hj, paste_out _ _ hi hj]

variable (B : DoubleConfig ↥(K : Set V)) (C : DoubleConfig V)

theorem restrict_paste : restrictPair K (paste K B C) = B :=
  Prod.ext (restrict_pasteCopy B.1 C.1) (restrict_pasteCopy B.2 C.2)

variable [Fintype V] {G : SimpleGraph V} {A : Finset V} {v : V}

theorem paste_mem_iff (i j : V) :
    s(i,j) ∈ doubleMarks (paste K B C) ↔
      (∃ hi : i ∈ K, ∃ hj : j ∈ K, s(⟨i,hi⟩,⟨j,hj⟩) ∈ doubleMarks B) ∨
      (i ∉ K ∧ j ∉ K ∧ s(i,j) ∈ doubleMarks C) := by
  by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
  · simp only [hi, hj, not_true_eq_false, false_and, or_false, exists_true_left]
    rw [← not_iff_not, unmarked_iff, unmarked_iff]
    simp only [paste, paste_in _ _ hi hj]
  · simp [hi, hj, unmarked_iff, paste, paste_cross _ _ hi hj]
  · rw [Sym2.eq_swap]
    simp [hi, hj, unmarked_iff, paste, paste_cross _ _ hj hi]
  · simp [hi, hj]
    rw [← not_iff_not, unmarked_iff, unmarked_iff]
    simp only [paste, paste_out _ _ hi hj]

theorem outside_valid (ha : Valid G A C) : Valid G (A \ K) (outside K C) := by
  constructor
  · intro u hu
    by_cases h : u ∈ K
    · simp [outside, paste, pasteCopy, h]
    · have h' : u ∉ A := fun hm ↦ hu (Finset.mem_sdiff.mpr ⟨hm, h⟩)
      simpa [outside, paste, pasteCopy, h] using ha.site u h'
  · intro i j he
    rcases (paste_mem_iff _ _ i j).mp he with ⟨hi,hj,hm⟩ | ⟨hi,hj,hm⟩
    · exact False.elim ((unmarked_iff.mpr ⟨rfl,rfl⟩) hm)
    · obtain ⟨had,h1,h2⟩ := ha.edge i j hm
      exact ⟨had, Finset.mem_sdiff.mpr ⟨h1,hi⟩, Finset.mem_sdiff.mpr ⟨h2,hj⟩⟩

theorem paste_outside (hk : cluster v C = K) :
    paste K (restrictPair K C) (outside K C) = C := by
  have hz u hu w hw := unmarked_iff.mp (cluster_cut hk u hu w hw)
  exact Prod.ext (paste_recover C.1 K (fun u hu w hw ↦ (hz u hu w hw).1))
    (paste_recover C.2 K (fun u hu w hw ↦ (hz u hu w hw).2))

theorem outside_paste (ha : Valid G (A \ K) C) :
    outside K (paste K B C) = C := by
  have hn (u : V) (hu : u ∈ K) : u ∉ A \ K := fun h ↦ (Finset.mem_sdiff.mp h).2 hu
  have hz (u : V) (hu : u ∈ K) (w : V) :=
    unmarked_iff.mp (show s(u,w) ∉ doubleMarks C from fun h ↦ hn u hu (ha.edge u w h).2.1)
  exact Prod.ext
    (paste_drop B.1 C.1 (fun u hu ↦ (ha.site u (hn u hu)).1) (fun u hu w ↦ (hz u hu w).1))
    (paste_drop B.2 C.2 (fun u hu ↦ (ha.site u (hn u hu)).2) (fun u hu w ↦ (hz u hu w).2))

variable [DecidableRel G.Adj]

theorem paste_valid (hK : K ⊆ A) (hb : B ∈ doubleConfigs (G.induce (K : Set V)))
    (hc : Valid G (A \ K) C) : Valid G A (paste K B C) := by
  constructor
  · intro u hu
    have hn : u ∉ K := fun h ↦ hu (hK h)
    simpa [paste, pasteCopy, hn] using hc.site u (fun h ↦ hu (Finset.mem_sdiff.mp h).1)
  · intro i j he
    rcases (paste_mem_iff _ _ i j).mp he with ⟨hi,hj,hm⟩ | ⟨_,_,hm⟩
    · exact ⟨(mem_doubleConfigs.mp hb).1 _ _ hm, hK hi, hK hj⟩
    · obtain ⟨had,h1,h2⟩ := hc.edge _ _ hm
      exact ⟨had, (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩

theorem cluster_paste (hv : v ∈ K) (hb : B ∈ doubleConfigs (G.induce (K : Set V))) :
    cluster v (paste K B C) = K := by
  apply cluster_eq_of_cut hv
  · rw [← markGraph_restrict, restrict_paste]
    exact (mem_doubleConfigs.mp hb).2
  · intro i hi j hj he
    rcases (paste_mem_iff _ _ i j).mp he with ⟨_,h,_⟩ | ⟨h,_,_⟩
    · exact hj h
    · exact h hi

/-- Cutting at the marked component is bijective. The second factor
is the sum over *all* exterior configurations, including interior
zero entries of active tensors in the exterior. -/
theorem sum_cluster_factor (hv : v ∈ K) (hK : K ⊆ A)
    (F : DoubleConfig V → ℂ) (I : DoubleConfig ↥(K : Set V) → ℂ) (E : DoubleConfig V → ℂ)
    (hs : ∀ a, Valid G A a → cluster v a = K → F a = I (restrictPair K a) * E (outside K a)) :
    (∑ a ∈ (labels G A).filter (fun a ↦ cluster v a = K), F a) =
      (∑ b ∈ doubleConfigs (G.induce (K : Set V)), I b) * ∑ c ∈ labels G (A \ K), E c := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun a _ ↦ (restrictPair K a, outside K a))
    (fun p _ ↦ paste K p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨restrictPair_mem (mem_labels.mp ha) hk,
      mem_labels.mpr (outside_valid a (mem_labels.mp ha))⟩
  · rintro ⟨b,c⟩ h
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨mem_labels.mpr (paste_valid b c hK hb (mem_labels.mp hc)),
      cluster_paste b c hv hb⟩
  · exact fun a ha ↦ paste_outside a (Finset.mem_filter.mp ha).2
  · rintro ⟨b,c⟩ h
    exact Prod.ext (restrict_paste b c) (outside_paste b c
      (mem_labels.mp (Finset.mem_product.mp h).2))
  · intro a ha
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp ha
    exact hs a (mem_labels.mp ha) hk

end PEPSProofs.BiasConstant

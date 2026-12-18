import PEPSProofs.CheckerboardSevenRouteTwo

/-! Separate the internal bond of a dimer after splitting the incoming links. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

open SevenDimerCertificate (dimerBlock)
open SevenGiftCertificate.TracedDimer

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq N]
  {x y : V} {i j : Fin 3}
  {E : N ↪ Rim G (({y} ∪ {x}) ∪ S)} {e : I ↪ Rim G {x}} {f : J ↪ Rim G S}
  {d : I ↪ Rim G ({y} ∪ {x})} {p : I ⊕ J ≃ N}

omit [DecidableEq I] in
theorem dimer_labels (hp : PairProfile T S y e i j)
    (ha : ∀ t, (d t).val = (e t).val)
    (hd : Disjoint ({y} : Finset V) {x})
    (k : Records G 7 ({y} ∪ {x}) T) (b : LabelsOf I 7) :
    registered T d k b = merge (start {y} T) (registered T e)
      ((packRecords hp.white_closed hp.black_closed hd).symm k) ((),b) := by
  have he : Aligned d (noInputs G {y}) e (Equiv.emptySum Empty I) := ⟨fun a ↦ a.elim,ha⟩
  obtain ⟨⟨m,n⟩,rfl⟩ := (packRecords hp.white_closed hp.black_closed hd).surjective k
  rw [Equiv.symm_apply_apply, aligned_labels hp.white_closed hp.black_closed hd he]
  exact congrArg (fun t ↦ combine t (registered T e n b))
    (no_labels T m (splitLabels (Equiv.emptySum Empty I) b).1)

theorem aligned_dimer (hp : PairProfile T S y e i j)
    (ha : ∀ t, (d t).val = (e t).val) (hp' : Aligned E d f p)
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T E h U = dimerLaunch T y e (registered T f) (scaleAt 7 (powers G S T))
      h U (familyLaw J) (fun _ ↦ 1) family := by
  have hd : Disjoint ({y} : Finset V) {x} := by simp [hp.adjacent.ne]
  have hr := Finset.disjoint_union_left.mpr ⟨hp.white_closed,hp.black_closed⟩
  have hs := Finset.disjoint_union_left.mpr ⟨hp.white_away,hp.black_away⟩
  rw [aligned_integral hr hp.separated hs hp']
  simp only [dimerLaunch,one_mul]
  refine lintegral_congr fun z ↦ lintegral_congr fun w ↦ ?_
  refine align_moment
    ((packRecords hp.white_closed hp.black_closed hd).symm.prodCongr (Equiv.refl _))
    ((Equiv.uniqueProd _ Unit).symm.prodCongr (Equiv.refl _))
    ((Equiv.uniqueProd _ Unit).symm.prodCongr (Equiv.refl _)) ?_ _ _ ?_ _ _ _
  · rintro ⟨m,n⟩ ⟨b,c⟩
    exact congrArg (fun t ↦ combine t (registered T f n c)) (dimer_labels hp ha hd m b)
  · rintro ⟨b,c⟩ ⟨u,v⟩
    simp [attach,vacuum]

theorem aligned_dimer_drop (hp : PairProfile T S y e i j)
    (ha : ∀ t, (d t).val = (e t).val) (hp' : Aligned E d f p)
    (hf : ∀ t, (f t).val ∉ bonds G S (({y} ∪ {x}) ∪ T))
    (h : V → Option (Fin 2)) (hw : h y = none) (hc : MixedGifts) :
    stockedPair T E h ≤ pairRate (dimerBlock i j) (Fintype.card I) * stockedPair T f h := by
  have hr := Finset.disjoint_union_left.mpr ⟨hp.white_closed,hp.black_closed⟩
  have hs := Finset.disjoint_union_left.mpr ⟨hp.white_away,hp.black_away⟩
  rw [stockedPair, aligned_dimer hp ha hp', aligned_dimer hp ha hp']
  refine dimer_drop_step hp _ _ h _ _ (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) hw measurable_const family_measurable family_unit ?_ hc
  intro m q
  funext a
  rw [plug]
  split
  · rename_i h'
    exact (registered_clear hp.separated hr hs.symm f hf m q a (cross_reverse hs h')).symm
  rfl

theorem aligned_dimer_send (hp : PairProfile T S y e i j)
    (ha : ∀ t, (d t).val = (e t).val) (hp' : Aligned E d f p)
    (hf : ∀ t, (f t).val ∉ bonds G S (({y} ∪ {x}) ∪ T))
    (h : V → Option (Fin 2)) (hw : h y = none) (hc : MixedGifts)
    (a : Seam G ({y} ∪ {x}) S) (u : IncidentEdge G y) (hu : u.val = a.val) :
    stockedPair T E h ≤ pairRate (dimerBlock i j) (Fintype.card I) *
      stockedPair T (addArrival (Finset.disjoint_union_left.mpr
        ⟨hp.white_away,hp.black_away⟩) a f hf) h := by
  have hr := Finset.disjoint_union_left.mpr ⟨hp.white_closed,hp.black_closed⟩
  have hs := Finset.disjoint_union_left.mpr ⟨hp.white_away,hp.black_away⟩
  rw [stocked_step hr hp.separated hs, stockedPair, aligned_dimer hp ha hp', aligned_dimer hp ha hp']
  exact dimer_send_step hp _ _ h _ _ (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) hw measurable_const family_measurable family_unit a u hu hc

end PEPSProofs.ReadoutBorn.SevenBoundary

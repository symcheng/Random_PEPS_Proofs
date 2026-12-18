import PEPSProofs.CheckerboardSevenRouteRegroup

/-! A single-site route step carries all other pending links to the next graph. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq N]
  {v : V} {E : N ↪ Rim G ({v} ∪ S)} {e : I ↪ Rim G {v}} {f : J ↪ Rim G S}
  {p : I ⊕ J ≃ N} {b : CheckerboardSevenBlock}

theorem aligned_drop (hr : Disjoint ({v} : Finset V) T) (hs : Disjoint S T)
    (hd : Disjoint ({v} : Finset V) S) (hp : Aligned E e f p)
    (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hf : ∀ j, (f j).val ∉ bonds G S ({v} ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (h : V → Option (Fin 2)) (hq : h v = none ∨ b.blackCount = 1) :
    stockedPair T E h ≤ pairRate b (Fintype.card I) * stockedPair T f h := by
  rw [aligned_front hr hs hd hp]
  refine drop_pair hr hs hd e he hb hi hk _ _ h _ _ measurable_const family_measurable
    family_unit hq ?_
  intro m q
  funext a
  rw [plug]
  split
  · rename_i ha
    exact (registered_clear hs hr hd.symm f hf m q a (cross_reverse hd ha)).symm
  rfl

theorem aligned_send (hr : Disjoint ({v} : Finset V) T) (hs : Disjoint S T)
    (hd : Disjoint ({v} : Finset V) S) (hp : Aligned E e f p)
    (he : ∀ i, (e i).val ∉ bonds G {v} (S ∪ T))
    (hf : ∀ j, (f j).val ∉ bonds G S ({v} ∪ T))
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (a : Seam G {v} S) (h : V → Option (Fin 2)) (hq : h v = none) :
    stockedPair T E h ≤ pairRate b (Fintype.card I) * stockedPair T (addArrival hd a f hf) h := by
  rw [aligned_front hr hs hd hp, stocked_step hr hs hd]
  exact send_pair hr hs hd e he hb hi hk _ _ h _ _ measurable_const family_measurable
    family_unit a (Finset.mem_univ v) (Finset.mem_univ v) hq

open SevenGiftCertificate.TracedDimer (singleMoment)

theorem stocked_point (hr : Disjoint ({v} : Finset V) T)
    (he : ∀ i, (e i).val ∉ bonds G {v} T) (hk : Fintype.card I ≤ 2)
    (h : V → Option (Fin 2)) :
    stocked T e h Finset.univ =
      singleMoment (rowCount (h v) * 7 ^ supportDegree G T v) (Fintype.card I) := by
  rw [stocked_integral, ← count_family I hk (Nat.mul_pos (rows_pos _) (by positivity))]
  refine lintegral_congr fun z ↦ ?_
  rw [← net_moment, point_powers, point_degree G v T]
  exact point_moment (registered_distinct hr e he) (card_records G 7 v T)
    h _ (Finset.mem_univ _) _ _

theorem stocked_last (hr : Disjoint ({v} : Finset V) T)
    (he : ∀ i, (e i).val ∉ bonds G {v} T)
    (hb : b.internalEdge = 0) (hi : supportDegree G T v = b.firstEarlier)
    (hk : Fintype.card I ≤ b.capacity)
    (h : V → Option (Fin 2)) (hq : h v = none ∨ b.blackCount = 1) :
    stockedPair T e h ≤ pairRate b (Fintype.card I) := by
  have hc := point_capacity hb hk
  rw [stockedPair, stocked_point hr he hc, stocked_point hr he hc, hi]
  exact mul_le_mul' (mixed_point_price hb hk _ hq) (traced_point_price hb hk)

def noInputs (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) : Empty ↪ Rim G R :=
  ⟨Empty.elim,fun i ↦ i.elim⟩

theorem no_labels (T : Finset V) (k : Records G 7 R T) (b : LabelsOf Empty 7) :
    registered T (noInputs G R) k b = start R T k () := by
  funext a
  by_cases ha : a.val ∈ bonds G R T
  · rw [registered_bond _ _ _ _ _ ha, start, dite_eq_left ha]
  rw [start, dite_eq_right ha]
  exact registered_else T _ k b a ha (by rintro ⟨i,_⟩; exact i.elim)

theorem stocked_empty {W : Finset V} (hW : W \ T = R)
    (h : V → Option (Fin 2)) (U : Finset V) :
    charge G T W h U = stocked T (noInputs G R) h U := by
  rw [charge_initial, hW, initial, net_moment, stocked_integral]
  symm
  have hm : ∀ z : Draws Empty, moment (gaussianGraphLaw G 7 2)
      (kernel (RegionCut G R) (port (registered T (noInputs G R))) (scaleAt 7 (powers G R T))
        (effectWeight 0 h) U) (8 / 3) (family z) =
      moment (gaussianGraphLaw G 7 2)
        (kernel (RegionCut G R) (port (start R T)) (scaleAt 7 (powers G R T))
          (effectWeight 0 h) U) (8 / 3) vacuum := by
    intro z
    refine align_moment (Equiv.refl _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) ?_ _ _ ?_ _ _ _
    · exact fun k b ↦ no_labels T k b
    · intro i j
      simp [family,vacuum]
  simp_rw [hm]
  simp

theorem white_send (hr : Disjoint ({v} : Finset V) T) (hs : Disjoint S T)
    (hd : Disjoint ({v} : Finset V) S) {D : J ↪ Rim G ({v} ∪ S)}
    (hp : ∀ i, (D i).val = (f i).val)
    (hf : ∀ j, (f j).val ∉ bonds G S ({v} ∪ T))
    {i : Fin 3} (hi : supportDegree G (S ∪ T) v = i.val + 2)
    (a : Seam G {v} S) (h : V → Option (Fin 2)) (hq : h v = none) :
    stockedPair T D h ≤ pairRate (.inr (.inl i)) 0 * stockedPair T (addArrival hd a f hf) h := by
  have hal : Aligned D (noInputs G {v}) f (Equiv.emptySum Empty J) :=
    ⟨fun x ↦ x.elim,hp⟩
  have hk : Fintype.card Empty ≤ CheckerboardSevenBlock.capacity (.inr (.inl i)) := by simp
  simpa only [Fintype.card_empty] using
    (aligned_send (b := .inr (.inl i)) hr hs hd hal (fun x ↦ x.elim) hf rfl hi hk a h hq)

end PEPSProofs.ReadoutBorn.SevenBoundary

import PEPSProofs.CheckerboardSevenGraphPairGather

/-! A graph dimer with the incoming edge family on its black end has exactly the two-array cost. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M : Type*} [Fintype B] [Fintype J] [Fintype K] [Fintype M]
  {I : Type*} [Fintype I] [DecidableEq I]

theorem cross_reverse (hd : Disjoint R S) {f : ManyBody.Edge G}
    (hf : Cross R S f) : Cross S R f := by
  apply (bonds_seam hd.symm).mp
  rw [bonds_rev]
  exact (bonds_seam hd).mpr hf

theorem card_records (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (T : Finset V) :
    Fintype.card (Records G D {x} T) = D ^ supportDegree G T x := by
  rw [← point_degree]
  simp only [Records, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

set_option synthInstance.maxSize 512 in
theorem registered_pair (hy : Disjoint ({y} : Finset V) T) (hx : Disjoint ({x} : Finset V) T)
    (ha : G.Adj y x) (e : I ↪ Rim G {x}) (he : ∀ i, (e i).val ∉ bonds G {x} ({y} ∪ T))
    (h : V → Option (Fin 2)) (A : Finset V) (hyA : y ∈ A) (hxA : x ∈ A)
    (r : ℝ) (ψ : Input (LabelsOf I 7) J) :
    moment (gaussianGraphLaw G 7 2)
      (net ({y} ∪ {x}) (merge (start {y} T) (registered T e))
        (scaleAt 7 (powers G ({y} ∪ {x}) T)) (effectWeight 0 h) A) r (attach ψ vacuum) =
      arrayMoment (rowCount (h x) * 7 ^ supportDegree G T x)
        (rowCount (h y) * 7 ^ supportDegree G T y) r ψ := by
  have hd : Disjoint ({y} : Finset V) {x} := by simp [ha.ne]
  rw [scaleAt_union hy hx hd, point_powers, point_powers, point_degree G y T,
    point_degree G x T, adjacent_count ha]
  refine graph_pair_moment hd ha (start_distinct hy) (registered_separate hx e he)
    ?_ ?_ (card_records G 7 y T) (card_records G 7 x T) h A hyA hxA r ψ
  · intro k b f hf
    exact dite_eq_right (cross_prior hx hy hd.symm (cross_reverse hd hf))
  · intro m b f hf
    exact registered_clear hx hy hd.symm e he m b f (cross_reverse hd hf)

set_option synthInstance.maxSize 512 in
theorem graph_pair_cost (hy : Disjoint ({y} : Finset V) T) (hx : Disjoint ({x} : Finset V) T)
    (hs : Disjoint S T) (hys : Disjoint ({y} : Finset V) S) (hxs : Disjoint ({x} : Finset V) S)
    (ha : G.Adj y x) (e : I ↪ Rim G {x}) (he : ∀ i, (e i).val ∉ bonds G {x} ({y} ∪ (S ∪ T)))
    (h : V → Option (Fin 2)) (A : Finset V) (hyA : y ∈ A) (hxA : x ∈ A)
    (r : ℝ) (ψ : Input (LabelsOf I 7) J) :
    blockCost ({y} ∪ {x}) S (merge (start {y} T) (registered T e))
      (scaleAt 7 (powers G ({y} ∪ {x}) T + (bonds G ({y} ∪ {x}) S).card))
      (effectWeight 0 h) A r (attach ψ vacuum) =
      arrayMoment (rowCount (h x) * 7 ^ supportDegree G (S ∪ T) x)
        (rowCount (h y) * 7 ^ supportDegree G (S ∪ T) y) r ψ := by
  have hd : Disjoint ({y} : Finset V) {x} := by simp [ha.ne]
  rw [paired_gather hy hx hs hys hxs hd]
  exact registered_pair (Finset.disjoint_union_right.mpr ⟨hys,hy⟩)
    (Finset.disjoint_union_right.mpr ⟨hxs,hx⟩) ha e he h A hyA hxA r ψ

end PEPSProofs.ReadoutBorn.SevenBoundary

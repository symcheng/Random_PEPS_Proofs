import PEPSProofs.CheckerboardSevenSpliceRecords

/-! Collect the exposed joining labels and the original closed labels in one register. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}

def reversedBonds (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) :
    ↥(bonds G R S) ≃ ↥(bonds G S R) :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [mem_bonds, mem_bonds, or_comm]

def seamList (G : SimpleGraph V) [DecidableRel G.Adj] (hd : Disjoint R S) :
    Seam G R S ≃ ↥(bonds G S R) :=
  (Equiv.subtypeEquivRight (fun _ ↦ (bonds_seam hd).symm)).trans (reversedBonds G R S)

theorem bonds_rev (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) :
    bonds G R S = bonds G S R := by
  ext e
  rw [mem_bonds, mem_bonds, or_comm]

def gather (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    SeamLabels G R S D × Records G D R T ≃ Records G D R (S ∪ T) :=
  (((seamList G hd).arrowCongr (Equiv.refl _)).prodCongr
    ((reversedBonds G R T).arrowCongr (Equiv.refl _))).trans
      ((packRecords hd.symm hr.symm hs).trans
        ((reversedBonds G (S ∪ T) R).arrowCongr (Equiv.refl _)))

theorem gather_seam (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (μ : SeamLabels G R S D) (k : Records G D R T) (e : Seam G R S)
    (h : e.val ∈ bonds G R (S ∪ T)) :
    gather hr hs hd (μ,k) ⟨e.val,h⟩ = μ e := by
  let u := (seamList G hd).arrowCongr (Equiv.refl (Fin D)) μ
  let v := (reversedBonds G R T).arrowCongr (Equiv.refl (Fin D)) k
  exact pack_left hd.symm hr.symm hs u v ((seamList G hd) e).property
    ((reversedBonds G R (S ∪ T)) ⟨e.val,h⟩).property

theorem gather_prior (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (μ : SeamLabels G R S D) (k : Records G D R T) (e : ↥(bonds G R T))
    (h : e.val ∈ bonds G R (S ∪ T)) :
    gather hr hs hd (μ,k) ⟨e.val,h⟩ = k e := by
  let u := (seamList G hd).arrowCongr (Equiv.refl (Fin D)) μ
  let v := (reversedBonds G R T).arrowCongr (Equiv.refl (Fin D)) k
  exact pack_right hd.symm hr.symm hs u v ((reversedBonds G R T) e).property
    ((reversedBonds G R (S ∪ T)) ⟨e.val,h⟩).property

theorem cross_prior (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) {e : Edge G} (h : Cross R S e) :
    e ∉ bonds G S T := by
  have hd' := bonds_disjoint (G := G) hd hs.symm hr
  rw [bonds_rev G T S] at hd'
  exact Finset.disjoint_left.mp hd' ((bonds_seam hd).mpr h)

theorem start_zero [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (l : Records G D S T) (p : Unit) :
    plug (R := R) (S := S) (fun _ ↦ 0) (start S T l p) = start S T l p := by
  funext e
  unfold plug
  split
  · rename_i hc
    rw [start, dite_eq_right (cross_prior hr hs hd hc)]
  · rfl

theorem start_gather [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (μ : SeamLabels G R S D) (k : Records G D R T) :
    start R (S ∪ T) (gather hr hs hd (μ,k)) () =
      plug μ (start R T k ()) := by
  funext e
  have hu : e.val ∈ bonds G R (S ∪ T) ↔ e.val ∈ bonds G R S ∨ e.val ∈ bonds G R T := by
    rw [bonds_rev G R (S ∪ T), bonds_union, Finset.mem_union, bonds_rev G S R, bonds_rev G T R]
  unfold plug
  split
  · rename_i hc
    rw [start, dite_eq_left (hu.mpr (Or.inl ((bonds_seam hd).mpr hc)))]
    exact gather_seam hr hs hd μ k ⟨e.val,hc⟩ _
  · rename_i hc
    by_cases he : e.val ∈ bonds G R T
    · rw [start, start, dite_eq_left he, dite_eq_left (hu.mpr (Or.inr he))]
      exact gather_prior hr hs hd μ k ⟨e.val,he⟩ _
    have hn : e.val ∉ bonds G R (S ∪ T) :=
      fun h ↦ hc ((bonds_seam hd).mp ((hu.mp h).resolve_right he))
    rw [start, start, dite_eq_right he, dite_eq_right hn]

theorem powers_collect (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    powers G R (S ∪ T) = powers G R T + (bonds G R S).card := by
  rw [powers, bonds_rev G R (S ∪ T), bonds_union,
    Finset.card_union_of_disjoint (bonds_disjoint hd.symm hr.symm hs),
    bonds_rev G S R, bonds_rev G T R, powers]
  omega

end PEPSProofs.ReadoutBorn.SevenBoundary

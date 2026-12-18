import PEPSProofs.CheckerboardSevenSplicePermute
import PEPSProofs.CheckerboardSevenFanTransport

/-! The abstract loose labels are exactly the other bonds joining the two regions. -/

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
  {M P Q J : Type*}

def others (a : Seam G R S) : Finset (RegionCut G S).BoundaryEdge :=
  Finset.univ.filter fun e ↦ Cross R S e.val ∧ e.val ≠ a.val

attribute [local instance] looseIndices

theorem mem_others (a : Seam G R S) (e : (RegionCut G S).BoundaryEdge) :
    e ∈ others a ↔ Cross R S e.val ∧ e.val ≠ a.val := by
  simp only [others, Finset.mem_filter, Finset.mem_univ, true_and]

def otherBonds (hd : Disjoint R S) (a : Seam G R S) :
    {e : Seam G R S // e ≠ a} ≃ ↥(others a) where
  toFun e := ⟨outgoing hd e.val, (mem_others a _).mpr
    ⟨e.val.property, fun h ↦ e.property (Subtype.ext h)⟩⟩
  invFun e :=
    let h := (mem_others a e.val).mp e.property
    ⟨⟨e.val.val,h.1⟩, fun he ↦ h.2 (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sortBonds (hd : Disjoint R S) (a : Seam G R S) (D : ℕ) :
    SeamLabels G R S D ≃ Loose (others a) D × Fin D :=
  (Equiv.funSplitAt a (Fin D)).trans ((Equiv.prodComm _ _).trans
    (((otherBonds hd a).arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)))

theorem sorted_mark (hd : Disjoint R S) (a : Seam G R S) (μ : SeamLabels G R S D) :
    (sortBonds hd a D μ).2 = μ a := by
  rfl

theorem sorted_other (hd : Disjoint R S) (a : Seam G R S) (μ : SeamLabels G R S D)
    (e : (RegionCut G S).BoundaryEdge) (he : e ∈ others a) :
    (sortBonds hd a D μ).1 ⟨e,he⟩ = μ ⟨e.val, ((mem_others a e).mp he).1⟩ := by
  rfl

def mark (a : Seam G R S) (H : M → P → Rim G S → Fin D)
    (m : M) (d : Fin D) (p : P) (e : (RegionCut G S).BoundaryEdge) :=
  if e.val = a.val then d else port H m p e

theorem overlay_sorted (hd : Disjoint R S) (a : Seam G R S) (H : M → P → Rim G S → Fin D)
    (m : M) (μ : SeamLabels G R S D) (p : P) :
    overlay (others a) (mark a H) m (sortBonds hd a D μ,p) =
      port (feed R S H) m (μ,p) := by
  funext e
  change overlay _ _ _ _ e =
    if h : Cross R S e.val then μ ⟨e.val,h⟩ else port H m p e
  by_cases he : e ∈ others a
  · rw [overlay, dite_eq_left he, sorted_other hd a μ e he,
      dite_eq_left ((mem_others a e).mp he).1]
  rw [overlay, dite_eq_right he, mark, sorted_mark]
  by_cases hc : Cross R S e.val
  · have ha : e.val = a.val := by
      by_contra hn
      exact he ((mem_others a e).mpr ⟨hc,hn⟩)
    rw [ite_eq_left ha, dite_eq_left hc]
    exact congrArg μ (Subtype.ext ha.symm)
  have ha : e.val ≠ a.val := fun h ↦ hc (h.symm ▸ a.property)
  rw [ite_eq_right ha, dite_eq_right hc]

end PEPSProofs.ReadoutBorn.SevenBoundary

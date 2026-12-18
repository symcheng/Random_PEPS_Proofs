import PEPSProofs.FrontierDetachedEnergy
import PEPSProofs.FrontierInitialBound

/-! Identify the detached factor with the physical profile at the cut
retaining just the selected legs of x. All other selected legs are traced. -/

open Matrix
open scoped Matrix Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (AtVertex)

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
def checkerboardRootOnly (c : Cut G) (x : V) : Cut G :=
  c.restrict (c.selected.filter fun q ↦ q.1 = x) (Finset.filter_subset _ _)

omit [Fintype V] [DecidableRel G.Adj] in
theorem checkerboard_rootOnly_selected (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (e : c.BoundaryEdge) :
    (checkerboardRootOnly c x).IsSelected e ↔ c.IsSelected e ∧ AtVertex x e.val := by
  change ((e.val.val.1, e.val.val.2) ∈ c.selected.filter (fun q ↦ q.1 = x) ∨
    (e.val.val.2, e.val.val.1) ∈ c.selected.filter (fun q ↦ q.1 = x)) ↔ _
  simp only [Finset.mem_filter]
  constructor
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · exact ⟨Or.inl h, Or.inl he⟩
    · exact ⟨Or.inr h, Or.inr he⟩
  · rintro ⟨h | h, he⟩
    · exact Or.inl ⟨h, he.resolve_right (fun hh ↦ hx (hh ▸ (c.valid _ h).2.2))⟩
    · exact Or.inr ⟨h, he.resolve_left (fun hh ↦ hx (hh ▸ (c.valid _ h).2.2))⟩

def checkerboardRootIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (checkerboardRootOnly c x).SelectedEdge ≃ c.RootSelectedEdge x where
  toFun e :=
    let h := (checkerboard_rootOnly_selected c x hx e.val).mp e.property
    ⟨⟨e.val, h.2⟩, h.1⟩
  invFun e := ⟨e.val.val, (checkerboard_rootOnly_selected c x hx e.val.val).mpr
    ⟨e.property, e.val.property⟩⟩
  left_inv _ := by rfl
  right_inv _ := rfl

def checkerboardTracedIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.NewlyTraced (checkerboardRootOnly c x).selected ≃ c.OtherSelectedEdge x where
  toFun e := ⟨⟨e.val.val, fun h ↦ e.property
    ((checkerboard_rootOnly_selected c x hx e.val.val).mpr ⟨e.val.property, h⟩)⟩, e.val.property⟩
  invFun e := ⟨⟨e.val.val, e.property⟩, fun h ↦ e.val.property
    ((checkerboard_rootOnly_selected c x hx e.val.val).mp h).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem checkerboard_rootOnly_marginal (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    let a := (checkerboardRootIndex c x hx).arrowCongr (Equiv.refl (Fin D))
    let s := (c.splitSelectedFrontier (D := D) x).symm
    Matrix.partialTraceRight ((c.selectedState A U).submatrix s s) =
      ((checkerboardRootOnly c x).selectedState A U).submatrix a.symm a.symm := by
  intro a s
  let Q := (checkerboardRootOnly c x).selected
  have hQ : Q ⊆ c.selected := Finset.filter_subset _ _
  let b := (checkerboardTracedIndex c x hx).arrowCongr (Equiv.refl (Fin D))
  let d : (c.SelectedEdge → Fin D) ≃
      ((checkerboardRootOnly c x).SelectedEdge → Fin D) × (c.NewlyTraced Q → Fin D) :=
    c.splitSelected Q hQ
  have he : d.trans (a.prodCongr b) = c.splitSelectedFrontier x := by
    apply Equiv.ext
    intro z
    apply Prod.ext <;> funext i <;> rfl
  have hr : (checkerboardRootOnly c x).selectedState A U =
      Matrix.partialTraceRight ((c.selectedState A U).submatrix d.symm d.symm) :=
    c.selectedState_restrict Q hQ A U
  unfold s
  rw [← he]
  change Matrix.partialTraceRight ((c.selectedState A U).submatrix
    (d.symm ∘ (a.prodCongr b).symm) (d.symm ∘ (a.prodCongr b).symm)) = _
  rw [← Matrix.submatrix_submatrix, Matrix.partialTraceRight_submatrix_prod_equiv a b, ← hr]

theorem checkerboard_detached_profile (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hf : c.freshNeighbors x = ∅)
    (hu : x ∈ U) (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    c.detachedRootEnergy x hx A = (checkerboardRootOnly c x).observedProfileEnergy A U := by
  classical
  have h := checkerboard_rootOnly_marginal c x hx A U
  have hfactor := c.selectedState_detached_factor x hx A U hf ht
  dsimp only at h hfactor
  rw [hfactor, c.selectedRootBath_active x hx A U hu, Matrix.partialTraceRight_kronecker,
    Matrix.trace_partialTraceLeft, Matrix.trace_submatrix_equiv,
    (c.fullDeletion x).selectedState_trace _ _ ht, one_smul] at h
  unfold Cut.detachedRootEnergy Cut.detachedChannelEnergy
  dsimp only
  rw [h]
  exact Cut.named_coordinate_energy_reindex (checkerboardRootIndex c x hx).symm
    ((checkerboardRootOnly c x).selectedState A U)

theorem checkerboard_detached_factor (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U B : Finset V) (hf : c.freshNeighbors x = ∅)
    (hu : x ∈ U) (hb : x ∈ B) (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (ht' : ((c.fullDeletion x).cutGram A B).trace ≠ 0) :
    c.observedErrorAt A B U = (checkerboardRootOnly c x).observedProfileEnergy A U *
      (c.fullDeletion x).observedErrorAt A B U := by
  classical
  have h := c.selectedState_detached_active_sub x hx A B U hf hb hu ht' ht
  dsimp only at h
  have hs := c.detachedSpectator_coordinate_energy x hx hf A B U
  rw [c.observedErrorAt_of_detached_factor x A B U _ _ h, hs,
    ← checkerboard_detached_profile c x hx A U hf hu ht]
  rfl

theorem checkerboard_rootOnly_data (c : Cut G) (x : V) (hx : x ∈ c.selectedEndpoints) :
    (checkerboardRootOnly c x).selectedEndpoints = {x} ∧
      (checkerboardRootOnly c x).profile x = c.profile x := by
  constructor
  · change (c.selected.filter fun q ↦ q.1 = x).image Prod.fst = {x}
    ext v
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro he
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hax⟩, hax.trans he.symm⟩
  · have he : (checkerboardRootOnly c x).selectedAt x = c.selectedAt x := by
      ext v
      rw [Cut.mem_selectedAt, Cut.mem_selectedAt]
      exact ⟨fun h ↦ (Finset.mem_filter.mp h).1, fun h ↦ Finset.mem_filter.mpr ⟨h, rfl⟩⟩
    rw [Cut.profile, Cut.profile, he]
    rfl

end PEPSProofs.ReadoutBorn

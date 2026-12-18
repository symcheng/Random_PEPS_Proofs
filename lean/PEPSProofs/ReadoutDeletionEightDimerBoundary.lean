import PEPSProofs.FrontierGraphCut
import Mathlib.Analysis.Matrix.Order

/-! Inactive exterior endpoints put independent identity operators on
the selected boundary legs of an arbitrary PEPS cut. -/

open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix MatrixOrder Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

omit [Fintype V] in
private theorem cutAtSite_update_boundary (c : FrontierFive.Cut G) (e : c.BoundaryEdge)
    (v : c.Remaining) (k : c.InternalEdge → Fin D) (b : c.BoundaryEdge → Fin D) (a : Fin D)
    (f : IncidentEdge G v.val) :
    c.cutAtSite v k (Function.update b e a) f =
      if f.val = e.val then a else c.cutAtSite v k b f := by
  by_cases h : f.val = e.val
  · have hn : ¬ c.IsInternal f.val := by
      rw [h]
      obtain hl | hr := e.property
      · exact fun h ↦ h.1 hl.1
      · exact fun h ↦ h.2 hr.2
    have he : (⟨f.val, c.boundary_of_not_internal v f hn⟩ : c.BoundaryEdge) = e :=
      Subtype.ext h
    simp only [cutAtSite, dite_eq_right hn, he, Function.update_self, ite_eq_left h]
  · unfold cutAtSite
    rw [ite_eq_right h]
    split
    · rfl
    · rename_i hn
      have hf : (⟨f.val, c.boundary_of_not_internal v f hn⟩ : c.BoundaryEdge) ≠ e :=
        fun eq ↦ h (congrArg (fun z : c.BoundaryEdge ↦ z.val) eq)
      exact Function.update_of_ne hf a b

/-- A boundary leg whose surviving endpoint is inactive gives a scalar
identity factor in the exterior Gram. -/
theorem cutGram_closed_boundary_leg (c : FrontierFive.Cut G) (A : SiteRows G D p)
    (U : Finset V) (e : c.BoundaryEdge)
    (hClosed : ∀ v : c.Remaining, (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U)
    (i j : c.BoundaryEdge → Fin D) (a : Fin D) :
    c.cutGram A U i j = if i e = j e then
      c.cutGram A U (Function.update i e a) (Function.update j e a) else 0 := by
  classical
  by_cases heq : i e = j e
  · rw [ite_eq_left heq, cutGram_apply, cutGram_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hAct : v.val ∈ U
    · have hNo (f : IncidentEdge G v.val) : f.val ≠ e.val := fun h ↦ hClosed v (h ▸ f.property) hAct
      have hUpdate (η : c.InternalEdge → Fin D) (b : c.BoundaryEdge → Fin D) :
          c.cutAtSite v η (Function.update b e a) = c.cutAtSite v η b := by
        funext f
        rw [cutAtSite_update_boundary, ite_eq_right (hNo f)]
      rw [hUpdate, hUpdate]
    · simp only [activityOperators, ite_eq_right hAct, Matrix.one_apply]
      have hEq :
          c.cutAtSite v k (Function.update j e a) = c.cutAtSite v l (Function.update i e a) ↔
            c.cutAtSite v k j = c.cutAtSite v l i := by
        simp only [funext_iff, cutAtSite_update_boundary]
        refine forall_congr' fun f ↦ ?_
        by_cases h : f.val = e.val
        · have hn : ¬ c.IsInternal f.val := by
            rw [h]
            obtain hl | hr := e.property
            · exact fun h ↦ h.1 hl.1
            · exact fun h ↦ h.2 hr.2
          have hh : (⟨f.val, c.boundary_of_not_internal v f hn⟩ : c.BoundaryEdge) = e := Subtype.ext h
          simp only [ite_eq_left h, cutAtSite, dite_eq_right hn, hh, heq]
        · simp only [ite_eq_right h]
      simp only [hEq]
  · rw [ite_eq_right heq, cutGram_apply]
    have hWitness : ∃ v : c.Remaining, ∃ f : IncidentEdge G v.val, f.val = e.val := by
      rcases e.property with hl | hr
      · exact ⟨⟨e.val.val.2, hl.2⟩, ⟨e.val, Or.inr rfl⟩, rfl⟩
      · exact ⟨⟨e.val.val.1, hr.1⟩, ⟨e.val, Or.inl rfl⟩, rfl⟩
    obtain ⟨v, f, hfe⟩ := hWitness
    have hv : v.val ∉ U := hClosed v (hfe ▸ f.property)
    have hf : ¬ c.IsInternal f.val := by
      rw [hfe]
      obtain hl | hr := e.property
      · exact fun h ↦ h.1 hl.1
      · exact fun h ↦ h.2 hr.2
    have hh : (⟨f.val, c.boundary_of_not_internal v f hf⟩ : c.BoundaryEdge) = e := Subtype.ext hfe
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hne : c.cutAtSite v k j ≠ c.cutAtSite v l i := by
      intro he
      have h := congrFun he f
      simp only [cutAtSite, dite_eq_right hf, hh] at h
      exact heq h.symm
    simp only [activityOperators, ite_eq_right hv, Matrix.one_apply_ne hne]

private def fillCutBoundary {c : FrontierFive.Cut G} (S : Finset c.BoundaryEdge)
    (a i : c.BoundaryEdge → Fin D) : c.BoundaryEdge → Fin D :=
  fun e ↦ if e ∈ S then a e else i e

/-- A family of inactive boundary legs gives the product identity
rule simultaneously in all selected cut labels. -/
theorem cutGram_closed_boundary_legs (c : FrontierFive.Cut G) (A : SiteRows G D p)
    (U : Finset V) (S : Finset c.BoundaryEdge)
    (hClosed : ∀ e ∈ S, ∀ v : c.Remaining, (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U)
    (i j a : c.BoundaryEdge → Fin D) :
    c.cutGram A U i j = if ∀ e ∈ S, i e = j e then
      c.cutGram A U (fillCutBoundary S a i) (fillCutBoundary S a j) else 0 := by
  classical
  induction S using Finset.induction_on generalizing i j with
  | empty =>
    have hEmpty (x : c.BoundaryEdge → Fin D) : fillCutBoundary ∅ a x = x := by
      funext f
      simp [fillCutBoundary]
    simp [hEmpty]
  | @insert e S he ih =>
    have hRest : ∀ f ∈ S, ∀ v : c.Remaining, (f.val.val.1 = v.val ∨ f.val.val.2 = v.val) → v.val ∉ U :=
      fun f hf ↦ hClosed f (Finset.mem_insert_of_mem hf)
    rw [cutGram_closed_boundary_leg c A U e (hClosed e (Finset.mem_insert_self _ _)) i j (a e)]
    by_cases heq : i e = j e
    · rw [ite_eq_left heq, ih hRest]
      have hMatch : (∀ f ∈ S, Function.update i e (a e) f = Function.update j e (a e) f) ↔
          ∀ f ∈ insert e S, i f = j f := by
        constructor
        · intro h f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact heq
          · simpa only [Function.update_of_ne (fun e' : f = e ↦ he (e' ▸ hf))] using h f hf
        · intro h f hf
          simpa only [Function.update_of_ne (fun e' : f = e ↦ he (e' ▸ hf))] using
            h f (Finset.mem_insert_of_mem hf)
      have hFill (x : c.BoundaryEdge → Fin D) :
          fillCutBoundary S a (Function.update x e (a e)) = fillCutBoundary (insert e S) a x := by
        funext f
        by_cases h : f = e
        · subst f
          simp [fillCutBoundary, he]
        · simp [fillCutBoundary, h]
      by_cases h : ∀ f ∈ insert e S, i f = j f
      · rw [ite_eq_left (hMatch.mpr h), ite_eq_left h, hFill i, hFill j]
      · rw [ite_eq_right (fun h' ↦ h (hMatch.mp h')), ite_eq_right h]
    · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq (h _ (Finset.mem_insert_self _ _)))]

end PEPSProofs.ReadoutBorn

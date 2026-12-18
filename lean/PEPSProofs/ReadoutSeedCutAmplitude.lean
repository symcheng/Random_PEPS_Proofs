import PEPSProofs.ReadoutSeedGraphSplit

/-! The native full amplitude is the contraction of the seed and exterior
cut amplitudes along their common exposed labels. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

set_option maxHeartbeats 1800000 in
theorem seedCut_amplitude_glue (A : SiteRows G D p) (U S : Finset V)
    (σ : (v : V) → Fin p ⊕ SiteIndex G D v) :
    (∑ η : Edge G → Fin D, ∏ v : V, partialAmplitude A U v (σ v) (atSite v η)) =
      ∑ b : (seedCut (G := G) S).BoundaryEdge → Fin D,
        (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
          (seedCut (G := G) S).cutAmplitude A U (fun v ↦ σ v.val) b := by
  classical
  let c := seedCut (G := G) S
  let d := seedCut (G := G) Sᶜ
  let e : Edge G ≃ c.BoundaryEdge ⊕ (d.InternalEdge ⊕ c.InternalEdge) := seedEdgeSplit S
  let f : (Edge G → Fin D) ≃
      (c.BoundaryEdge → Fin D) × ((d.InternalEdge → Fin D) × (c.InternalEdge → Fin D)) :=
    (Equiv.arrowCongr e (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _)))
  have h_f (b : c.BoundaryEdge → Fin D) (k : d.InternalEdge → Fin D) (l : c.InternalEdge → Fin D) :
      f.symm (b, k, l) = Sum.elim b (Sum.elim k l) ∘ e := rfl
  have hbd (b : c.BoundaryEdge) : e b.val = .inl b := by
    change seedEdgeSplit S b.val = .inl b
    rw [← seedEdgeSplit_symm_boundary S b, Equiv.apply_symm_apply]
  have hse (k : d.InternalEdge) : e k.val = .inr (.inl k) := by
    change seedEdgeSplit S k.val = .inr (.inl k)
    rw [← seedEdgeSplit_symm_seed S k, Equiv.apply_symm_apply]
  have hex (l : c.InternalEdge) : e l.val = .inr (.inr l) := by
    change seedEdgeSplit S l.val = .inr (.inr l)
    rw [← seedEdgeSplit_symm_exterior S l, Equiv.apply_symm_apply]
  have h_d (b : c.BoundaryEdge → Fin D) (k : d.InternalEdge → Fin D)
      (l : c.InternalEdge → Fin D) (v : d.Remaining) :
      atSite v.val (f.symm (b, k, l)) = d.cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm) := by
    funext j
    by_cases hj : d.IsInternal j.val
    · simp only [atSite, cutAtSite, h_f, Function.comp_apply, hse ⟨j.val, hj⟩, Sum.elim_inr,
        Sum.elim_inl]
      split_ifs
      rfl
    · have hb := d.boundary_of_not_internal v j hj
      have hb' : ((seedBoundaryEquiv S).symm ⟨j.val, hb⟩).val = j.val := rfl
      simp only [atSite, cutAtSite, hj, dite_false, h_f, Function.comp_apply]
      have he := hbd ((seedBoundaryEquiv S).symm ⟨j.val, hb⟩)
      rw [hb'] at he
      rw [he, Sum.elim_inl]
  have h_c (b : c.BoundaryEdge → Fin D) (k : d.InternalEdge → Fin D)
      (l : c.InternalEdge → Fin D) (v : c.Remaining) :
      atSite v.val (f.symm (b, k, l)) = c.cutAtSite v l b := by
    funext j
    by_cases hj : c.IsInternal j.val
    · simp only [atSite, cutAtSite, h_f, Function.comp_apply, hex ⟨j.val, hj⟩, Sum.elim_inr]
      split_ifs
      rfl
    · have hb := c.boundary_of_not_internal v j hj
      simp only [atSite, cutAtSite, hj, dite_false, h_f, Function.comp_apply, hbd ⟨j.val, hb⟩, Sum.elim_inl]
  let r : {v : V // ¬ (v ∉ Sᶜ)} ≃ c.Remaining :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [c, seedCut]
  let _ : Fintype ((d.InternalEdge → Fin D) × (c.InternalEdge → Fin D)) := instFintypeProd _ _
  let _ : Fintype ((c.BoundaryEdge → Fin D) × ((d.InternalEdge → Fin D) × (c.InternalEdge → Fin D))) :=
    instFintypeProd _ _
  rw [← f.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ b, ∑ k, ∑ l, ∏ v, partialAmplitude A U v (σ v) (atSite v (f.symm (b, k, l)))) =
    ∑ b, d.cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
      c.cutAmplitude A U (fun v ↦ σ v.val) b
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [cutAmplitude, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  let φ (v : V) := partialAmplitude A U v (σ v) (atSite v (f.symm (b, k, l)))
  change (∏ v, φ v) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∉ Sᶜ) φ]
  have hr : (∏ v : {v : V // ¬(v ∉ Sᶜ)}, φ v.val) = ∏ v : c.Remaining, φ v.val := by
    exact r.prod_comp (fun v ↦ φ v.val)
  rw [hr]
  have hLeft : (∏ v : d.Remaining, φ v.val) =
      ∏ v : d.Remaining, partialAmplitude A U v.val (σ v.val)
        (d.cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm)) :=
    Finset.prod_congr rfl fun v _ ↦ congrArg (partialAmplitude A U v.val (σ v.val)) (h_d b k l v)
  have hRight : (∏ v : c.Remaining, φ v.val) =
      ∏ v : c.Remaining, partialAmplitude A U v.val (σ v.val) (c.cutAtSite v l b) :=
    Finset.prod_congr rfl fun v _ ↦ congrArg (partialAmplitude A U v.val (σ v.val)) (h_c b k l v)
  exact congrArg₂ (· * ·) hLeft hRight

end PEPSProofs.ReadoutBorn

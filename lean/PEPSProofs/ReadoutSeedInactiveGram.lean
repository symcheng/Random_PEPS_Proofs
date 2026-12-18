import PEPSProofs.ReadoutSeedGraphSplit

/-! A completely inactive cut contributes the identity on exposed edges
and exactly one free bond sum per internal edge. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] in
private theorem seedCutLabels_eq_iff (c : FrontierFive.Cut G)
    (k l : c.InternalEdge → Fin D) (b b' : c.BoundaryEdge → Fin D) :
    (∀ v : c.Remaining, c.cutAtSite v k b = c.cutAtSite v l b') ↔ k = l ∧ b = b' := by
  constructor
  · intro h
    constructor
    · funext e
      let v : c.Remaining := ⟨e.val.val.1, e.property.1⟩
      let q : IncidentEdge G v.val := ⟨e.val, Or.inl rfl⟩
      have hq := congrFun (h v) q
      have he : c.IsInternal q.val := e.property
      rw [cutAtSite, cutAtSite, dite_eq_left he, dite_eq_left he] at hq
      exact hq
    · funext e
      have hj (v : c.Remaining) (q : IncidentEdge G v.val) (hq : q.val = e.val) : b e = b' e := by
        have hi : ¬ c.IsInternal q.val := by
          rw [hq]
          rcases e.property with hL | hR
          · exact fun h ↦ h.1 hL.1
          · exact fun h ↦ h.2 hR.2
        have h_eq := congrFun (h v) q
        rw [cutAtSite, cutAtSite, dite_eq_right hi, dite_eq_right hi] at h_eq
        have he : (⟨q.val, c.boundary_of_not_internal v q hi⟩ : c.BoundaryEdge) = e :=
          Subtype.ext hq
        rw [he] at h_eq
        exact h_eq
      rcases e.property with hL | hR
      · exact hj ⟨e.val.val.2, hL.2⟩ ⟨e.val, Or.inr rfl⟩ rfl
      · exact hj ⟨e.val.val.1, hR.1⟩ ⟨e.val, Or.inl rfl⟩ rfl
  · rintro ⟨rfl, rfl⟩ _
    rfl

/-- Tracing an inactive seed removes its dependence on the exterior
boundary labels, apart from pairing equal boundary configurations. -/
theorem seedCut_inactive_cutGram (c : FrontierFive.Cut G)
    (A : SiteRows G D p) (U : Finset V) (hU : ∀ v : c.Remaining, v.val ∉ U) :
    c.cutGram A U = (D : ℂ) ^ Fintype.card c.InternalEdge •
      (1 : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ) := by
  classical
  ext b b'
  rw [cutGram_apply]
  have h (k l : c.InternalEdge → Fin D) :
      (∏ v : c.Remaining, activityOperators A U v.val (c.cutAtSite v k b') (c.cutAtSite v l b)) =
        if k = l ∧ b' = b then 1 else 0 := by
    have hAct (v : c.Remaining) : activityOperators A U v.val = 1 := by simp [activityOperators, hU v]
    simp_rw [hAct]
    by_cases he : k = l ∧ b' = b
    · rcases he with ⟨rfl, rfl⟩
      simp
    · obtain ⟨v, hv⟩ := not_forall.mp (mt (seedCutLabels_eq_iff c k l b' b).mp he)
      rw [ite_eq_right he, Finset.prod_eq_zero (Finset.mem_univ v)]
      exact Matrix.one_apply_ne hv
  simp_rw [h]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hb : b' = b
  · subst b'
    simp only [and_true, Matrix.one_apply_eq, mul_one]
    have hδ (k : c.InternalEdge → Fin D) :
        (∑ l : c.InternalEdge → Fin D, if k = l then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        exact ite_eq_right (Ne.symm hl)
      · simp
    simp only [hδ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  · simp [hb, Matrix.one_apply_ne (Ne.symm hb)]

end PEPSProofs.ReadoutBorn

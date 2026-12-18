import PEPSProofs.ReadoutDeletionEightDimerRegisters

/-! Once both endpoints are active, the exact inside Gram uses only
the two physical rows at each endpoint. -/

open Matrix
open scoped Matrix BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

namespace ReadoutGraphDimer

private theorem activeCutRows_injective (P : ReadoutGraphDimer G) :
    Function.Injective (fun z : Fin p × Fin p ↦ P.activeCutRows (D := D) z.1 z.2) := by
  intro x y h
  have hL := congrFun h (P.vertex 0)
  have hR := congrFun h (P.vertex 1)
  simp only [activeCutRows, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.inl.injEq] at hL hR
  exact Prod.ext hL hR

private theorem activeCutRows_exists_inactive (P : ReadoutGraphDimer G) (z : P.inside.CutRows D p)
    (hz : ¬ ∃ w : Fin p × Fin p, P.activeCutRows w.1 w.2 = z) :
    ∃ v : P.inside.Remaining, ∃ i : SiteIndex G D v.val, z v = .inr i := by
  by_contra! h
  obtain ⟨l, hl⟩ : ∃ l, z (P.vertex 0) = Sum.inl l := by
    cases hL : z (P.vertex 0) with
    | inl l => exact ⟨l, rfl⟩
    | inr l => exact (h (P.vertex 0) l hL).elim
  obtain ⟨r, hr⟩ : ∃ r, z (P.vertex 1) = Sum.inl r := by
    cases hR : z (P.vertex 1) with
    | inl r => exact ⟨r, rfl⟩
    | inr r => exact (h (P.vertex 1) r hR).elim
  apply hz
  refine ⟨(l, r), ?_⟩
  funext v
  obtain ⟨i, rfl⟩ := P.vertex.surjective v
  fin_cases i <;> simp [activeCutRows, hl, hr]

/-- The same inside amplitude matrix in the product of the physical
registers of the two endpoints. -/
def activeCutAmplitude (P : ReadoutGraphDimer G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (Fin p × Fin p) (P.inside.BoundaryEdge → Fin D) ℂ :=
  (P.inside.cutAmplitude A U).submatrix (fun z ↦ P.activeCutRows z.1 z.2) id

/-- The dense Gram and its physical restriction agree exactly. -/
theorem inside_cutGram_eq_active (P : ReadoutGraphDimer G) (A : SiteRows G D p) (U : Finset V)
    (hU : P.sites ⊆ U) :
    P.inside.cutGram A U = (P.activeCutAmplitude A U)ᴴ * P.activeCutAmplitude A U := by
  classical
  ext x y
  let B := P.inside.cutAmplitude A U
  let f (z : P.inside.CutRows D p) := star (B z x) * B z y
  let g (z : Fin p × Fin p) := P.activeCutRows (D := D) z.1 z.2
  have hZ (z : P.inside.CutRows D p) (hz : ¬ ∃ w, g w = z) (b : P.inside.BoundaryEdge → Fin D) :
      B z b = 0 := by
    obtain ⟨v, i, hi⟩ := P.activeCutRows_exists_inactive z hz
    have hv : v.val ∈ U := hU (by simpa only [inside, seedCut, Finset.mem_compl, not_not] using v.property)
    simp only [B, cutAmplitude, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp [partialAmplitude, hv, hi]
  change (∑ z, f z) = ∑ w, f (g w)
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ P.activeCutRows_injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
  have hz' : ¬ ∃ w, g w = z := fun ⟨w, h⟩ ↦ hz (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h⟩)
  simp [f, hZ z hz']

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

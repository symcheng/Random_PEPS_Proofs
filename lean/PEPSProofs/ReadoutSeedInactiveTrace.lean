import PEPSProofs.FrontierGraphChannel

/-! The inactive seed denominator reduces to the exterior Gram trace, with
one factor of the bond dimension per seed edge that closes. -/

open scoped Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

theorem seedInactive_cutGram_trace (c d : FrontierFive.Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U) :
    (c.cutGram A U).trace = (D : ℂ) ^ Fintype.card (c.RootOpenEdge x) * (d.cutGram A U).trace := by
  let _ : Fintype ((c.FreshEdge x → Fin D) × (c.OtherOpenEdge x → Fin D)) := instFintypeProd _ _
  let K := d.cutGram A U
  have h := c.glueKernel_eq_bathChannel d x hx hd A U K
  rw [c.tensorMapId_inactiveRoot x hx A U hinactive] at h
  rw [c.cutGram_glue d x hx hd A U,
    ← Matrix.trace_submatrix_equiv (c.splitParentBoundary x).symm, h,
    Matrix.trace_kronecker, Matrix.trace_partialTraceLeft,
    Matrix.trace_submatrix_equiv, Matrix.trace_one, Fintype.card_fun]
  simp only [Fintype.card_fin, Nat.cast_pow, K]

end PEPSProofs.ReadoutBorn

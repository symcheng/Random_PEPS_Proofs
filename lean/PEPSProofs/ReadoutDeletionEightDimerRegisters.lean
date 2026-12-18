import PEPSProofs.ReadoutDeletionEightDimerGraph
import PEPSProofs.ReadoutSeedPathGaussians

/-! Relabel the actual adjacent graph vertices by their two physical
rows, their one shared virtual label, and their separate exteriors. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

/-- The two vertices of the original cut in endpoint order. -/
def vertex (P : ReadoutGraphDimer G) : Fin 2 ≃ SeedRemaining (G := G) P.sites := by
  let f (i : Fin 2) : SeedRemaining (G := G) P.sites :=
    ⟨![P.left, P.right] i, by fin_cases i <;> simp [seedCut, sites]⟩
  have hne := G.ne_of_adj P.adjacent
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hs : Function.Surjective f := by
    intro v
    have hv : v.val ∈ P.sites := by simpa only [seedCut, Finset.mem_compl, not_not] using v.property
    rcases Finset.mem_insert.mp hv with h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp h).symm⟩
  exact Equiv.ofBijective f ⟨hi, hs⟩

omit [DecidableRel G.Adj] in
theorem vertex_zero (P : ReadoutGraphDimer G) : (P.vertex 0).val = P.left := rfl

omit [DecidableRel G.Adj] in
theorem vertex_one (P : ReadoutGraphDimer G) : (P.vertex 1).val = P.right := rfl

/-- The shared bond is incident to either selected endpoint. -/
def localBond (P : ReadoutGraphDimer G) (i : Fin 2) : SeedInternalAt P.sites (P.vertex i) :=
  ⟨P.internalEdgeEquiv PUnit.unit, by
    fin_cases i
    · rcases ManyBody.Edge.ofAdj_endpoints P.adjacent with hl | hr
      · exact Or.inl hl.1
      · exact Or.inr hr.2
    · rcases ManyBody.Edge.ofAdj_endpoints P.adjacent with hl | hr
      · exact Or.inr hl.2
      · exact Or.inl hr.1⟩

/-- The global internal register is one virtual label. -/
def bondLabels (P : ReadoutGraphDimer G) (D : ℕ) :
    (P.inside.InternalEdge → Fin D) ≃ Fin D where
  toFun v := v (P.internalEdgeEquiv PUnit.unit)
  invFun i := fun _ ↦ i
  left_inv f := by
    funext e
    obtain ⟨u, rfl⟩ := P.internalEdgeEquiv.surjective e
    cases u
    rfl
  right_inv _ := rfl

/-- Both endpoints read the same shared virtual label. -/
def localLabels (P : ReadoutGraphDimer G) (i : Fin 2) (D : ℕ) :
    (SeedInternalAt P.sites (P.vertex i) → Fin D) ≃ Fin D where
  toFun v := v (P.localBond i)
  invFun n := fun _ ↦ n
  left_inv f := by
    funext e
    have h : P.localBond i = e := by
      obtain ⟨u, hu⟩ := P.internalEdgeEquiv.surjective e.val
      cases u
      exact Subtype.ext hu
    rw [h]
  right_inv _ := rfl

omit [DecidableRel G.Adj] in
theorem localLabels_apply_global (P : ReadoutGraphDimer G) (i : Fin 2) {D : ℕ}
    (k : P.inside.InternalEdge → Fin D) :
    P.localLabels i D (fun e ↦ k e.val) = P.bondLabels D k := rfl

/-- Split the boundary labels by which endpoint of the adjacent pair
they meet. -/
def boundaryPairLabels (P : ReadoutGraphDimer G) (D : ℕ) :
    (P.outside.BoundaryEdge → Fin D) ≃
      (SeedExteriorRegister P.sites (P.vertex 0) D × SeedExteriorRegister P.sites (P.vertex 1) D) :=
  (seedBoundaryGroupLabels P.sites).trans ((Equiv.piCongrLeft' _ P.vertex.symm).trans (piFinTwoEquiv _))

/-- Active rows use only the original physical row at each endpoint. -/
def activeCutRows (P : ReadoutGraphDimer G) {D p : ℕ} (u v : Fin p) : P.inside.CutRows D p :=
  fun w ↦ Sum.inl (![u, v] (P.vertex.symm w))

private theorem activeCutRows_at (P : ReadoutGraphDimer G) {D p : ℕ} (u v : Fin p) (i : Fin 2) :
    P.activeCutRows (D := D) u v (P.vertex i) = Sum.inl (![u, v] i) := by
  simp only [activeCutRows, Equiv.symm_apply_apply]

/-- The native inside amplitude on fully active endpoint rows is the
bilinear contraction over their one original bond. -/
theorem cutAmplitude_active_dimer (P : ReadoutGraphDimer G)
    {D : ℕ} (A : SiteRows G D 2) (U : Finset V) (hU : P.sites ⊆ U)
    (u v : Fin 2) (b : P.outside.BoundaryEdge → Fin D) :
    P.inside.cutAmplitude A U (P.activeCutRows u v) (b ∘ (seedBoundaryEquiv P.sites).symm) =
      (2 : ℂ)⁻¹ * ∑ k : P.inside.InternalEdge → Fin D,
        A P.left u (P.inside.cutAtSite (P.vertex 0) k (b ∘ (seedBoundaryEquiv P.sites).symm)) *
          A P.right v (P.inside.cutAtSite (P.vertex 1) k (b ∘ (seedBoundaryEquiv P.sites).symm)) := by
  simp only [cutAmplitude, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← P.vertex.prod_comp, Fin.prod_univ_two]
  have hl : P.left ∈ U := hU (by simp [sites])
  have hr : P.right ∈ U := hU (by simp [sites])
  simp only [activeCutRows_at, partialAmplitude, vertex_zero, vertex_one, hl, hr, ite_true,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  linear_combination hs *
    (A P.left u (P.inside.cutAtSite (P.vertex 0) k (b ∘ (seedBoundaryEquiv P.sites).symm)) *
      A P.right v (P.inside.cutAtSite (P.vertex 1) k (b ∘ (seedBoundaryEquiv P.sites).symm)))

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

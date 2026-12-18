import PEPSProofs.ReadoutSeedNativeJoin

/-! The native ratio dominates the physical three-site path energy with
its exact Gaussian normalization. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace SeedGraphPath

private def physicalRows (P : SeedGraphPath (G := G)) (o : SeedPathPhysical × P.ExteriorRows D) :
    (v : V) → Fin 2 ⊕ SiteIndex G D v :=
  fun v ↦ if h : v ∉ P.sites then o.2 ⟨v, h⟩
    else Sum.inl (P.readoutPhysicalEquiv.symm o.1 ⟨v, by
      simp only [seedCut, Finset.mem_compl, not_not]
      exact not_not.mp h⟩)

private theorem physicalRows_exterior (P : SeedGraphPath (G := G))
    (o : SeedPathPhysical × P.ExteriorRows D) (v : (seedCut (G := G) P.sites).Remaining) :
    P.physicalRows o v.val = o.2 v := by
  have hv : v.val ∉ P.sites := v.property
  rw [physicalRows, dite_eq_left hv]

private theorem physicalRows_seed (P : SeedGraphPath (G := G))
    (o : SeedPathPhysical × P.ExteriorRows D) (v : SeedRemaining (G := G) P.sites) :
    P.physicalRows o v.val = Sum.inl (P.readoutPhysicalEquiv.symm o.1 v) := by
  have hv : v.val ∈ P.sites := by simpa only [seedCut, Finset.mem_compl, not_not] using v.property
  rw [physicalRows, dite_eq_right (not_not.mpr hv)]

private def physicalRowsEmbedding (P : SeedGraphPath (G := G)) :
    SeedPathPhysical × P.ExteriorRows D ↪ ((v : V) → Fin 2 ⊕ SiteIndex G D v) where
  toFun := P.physicalRows
  inj' := by
    intro o z h
    apply Prod.ext
    · apply P.readoutPhysicalEquiv.symm.injective
      funext v
      have h := congrFun h v.val
      rw [P.physicalRows_seed, P.physicalRows_seed] at h
      exact Sum.inl.inj h
    · funext v
      have h := congrFun h v.val
      rw [P.physicalRows_exterior, P.physicalRows_exterior] at h
      exact h

set_option maxHeartbeats 1600000 in
theorem native_path_lower (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (U : Finset V) (hU : P.sites ⊆ U) (hD : 0 < D)
    (hρ : 0 < ((seedCut (G := G) P.sites).cutGram (gaussianGraphRows x) U).trace.re) :
    ‖seedTripleVector (P.boundarySource (gaussianGraphRows x) U).ofLp seedPathKernel
        (P.leftGaussian (x (P.vertex 0).val)) (P.centerGaussian (x (P.vertex 1).val))
        (P.rightGaussian (x (P.vertex 2).val))‖ ^ 2 / (64 * (D : ℝ) ^ 2) ≤
      partialContraction (gaussianGraphRows x) U / partialContraction (gaussianGraphRows x) (U \ P.sites) := by
  classical
  let c := seedCut (G := G) P.sites
  let d := seedCut (G := G) P.sitesᶜ
  let Q (σ : (v : V) → Fin 2 ⊕ SiteIndex G D v) :=
    Complex.normSq (∑ b : c.BoundaryEdge → Fin D,
      d.cutAmplitude (gaussianGraphRows x) U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv P.sites).symm) *
        seedExteriorUnit c (gaussianGraphRows x) U (b, fun v ↦ σ v.val))
  let g := seedTripleVector (P.boundarySource (gaussianGraphRows x) U).ofLp seedPathKernel
    (P.leftGaussian (x (P.vertex 0).val)) (P.centerGaussian (x (P.vertex 1).val))
    (P.rightGaussian (x (P.vertex 2).val))
  have hc : Fintype.card d.InternalEdge = 2 := (Fintype.card_congr P.bond.symm).trans (Fintype.card_fin 2)
  rw [seedCut_nativeRatio _ U P.sites hD hρ]
  change ‖g‖ ^ 2 / (64 * (D : ℝ) ^ 2) ≤ (∑ σ, Q σ) / (D : ℝ) ^ Fintype.card d.InternalEdge
  rw [hc, show ‖g‖ ^ 2 / (64 * (D : ℝ) ^ 2) = ((1 / 64 : ℝ) * ‖g‖ ^ 2) / (D : ℝ) ^ 2 by ring]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hQ (o : SeedPathPhysical × P.ExteriorRows D) :
      Q (P.physicalRows o) = (1 / 64 : ℝ) * ‖g o‖ ^ 2 := by
    have hs : (fun v : d.Remaining ↦ P.physicalRows o v.val) =
        (fun v ↦ Sum.inl (P.readoutPhysicalEquiv.symm o.1 v)) :=
      funext fun v ↦ P.physicalRows_seed o v
    have ht : (fun v : c.Remaining ↦ P.physicalRows o v.val) = o.2 :=
      funext fun v ↦ P.physicalRows_exterior o v
    unfold Q
    rw [hs, ht, P.native_path_join x U hU (P.readoutPhysicalEquiv.symm o.1) o.2,
      Equiv.apply_symm_apply, map_mul]
    have h8 : Complex.normSq (1 / 8 : ℂ) = (1 / 64 : ℝ) := by norm_num [Complex.normSq, Complex.div_re, Complex.div_im]
    rw [h8, Complex.normSq_eq_norm_sq]
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp_rw [← hQ]
  let e := P.physicalRowsEmbedding (D := D)
  change ∑ o, Q (e o) ≤ ∑ σ, Q σ
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Complex.normSq_nonneg _

end SeedGraphPath

end PEPSProofs.ReadoutBorn

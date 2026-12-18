import PEPSProofs.ReadoutSeedPathGaussians
import PEPSProofs.ReadoutSeedNativeRatio

/-! The actual three-site cut amplitude, with all three sites active,
equals the raw path coefficient times (2^{-3}). -/

open Matrix QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace SeedGraphPath

abbrev leftGaussian (P : SeedGraphPath (G := G)) (x : gaussianGraphSiteSample G D 2 (P.vertex 0).val) :=
  seedPathLocalGaussian P.sites (P.vertex 0) (P.leftLabels D) x

abbrev centerGaussian (P : SeedGraphPath (G := G)) (x : gaussianGraphSiteSample G D 2 (P.vertex 1).val) :=
  seedPathLocalGaussian P.sites (P.vertex 1) (P.centerLabels D) x

abbrev rightGaussian (P : SeedGraphPath (G := G)) (x : gaussianGraphSiteSample G D 2 (P.vertex 2).val) :=
  seedPathLocalGaussian P.sites (P.vertex 2) (P.rightLabels D) x

theorem cutAmplitude_active (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (U : Finset V) (hU : P.sites ⊆ U) (s : SeedRemaining (G := G) P.sites → Fin 2)
    (b : (seedCut (G := G) P.sites).BoundaryEdge → Fin D) :
    (seedCut (G := G) P.sitesᶜ).cutAmplitude (gaussianGraphRows x) U (fun v ↦ Sum.inl (s v))
      (b ∘ (seedBoundaryEquiv P.sites).symm) =
      (1 / 8 : ℂ) *
        ∑ k : Fin D × Fin D,
          P.leftGaussian (x (P.vertex 0).val) ((fun e ↦ b e.val), s (P.vertex 0), k.1) *
            P.centerGaussian (x (P.vertex 1).val) ((fun e ↦ b e.val), s (P.vertex 1), k) *
            P.rightGaussian (x (P.vertex 2).val) ((fun e ↦ b e.val), s (P.vertex 2), k.2) := by
  classical
  let c := seedCut (G := G) P.sites
  let d := seedCut (G := G) P.sitesᶜ
  let F (v : d.Remaining) (k : d.InternalEdge → Fin D) :=
    partialAmplitude (gaussianGraphRows x) U v.val (Sum.inl (s v))
      (d.cutAtSite v k (b ∘ (seedBoundaryEquiv P.sites).symm))
  have hAct (v : d.Remaining) : v.val ∈ U :=
    hU (by simpa only [d, seedCut, Finset.mem_compl, not_not] using v.property)
  have hLoc (v : d.Remaining) (k : d.InternalEdge → Fin D)
      {I : Type} [Fintype I] (e : (SeedInternalAt P.sites v → Fin D) ≃ I) :
      F v k = (1 / 2 : ℂ) *
        seedPathLocalGaussian P.sites v e (x v.val) ((fun a ↦ b a.val), s v, e (fun a ↦ k a.val)) := by
    simp only [F, partialAmplitude, hAct v, ite_true, Nat.cast_ofNat, d]
    rw [seedPathLocalGaussian_cutCoordinate P.sites v e, ← mul_assoc, ← pow_two, inv_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), one_div]
    rfl
  have hProd (k : d.InternalEdge → Fin D) :
      (∏ v : d.Remaining, F v k) =
        (1 / 8 : ℂ) *
          (P.leftGaussian (x (P.vertex 0).val) ((fun e ↦ b e.val), s (P.vertex 0), (P.bondLabels D k).1) *
            P.centerGaussian (x (P.vertex 1).val) ((fun e ↦ b e.val), s (P.vertex 1), P.bondLabels D k) *
            P.rightGaussian (x (P.vertex 2).val) ((fun e ↦ b e.val), s (P.vertex 2), (P.bondLabels D k).2)) := by
    rw [← (P.vertex.prod_comp (fun v ↦ F v k)), Fin.prod_univ_three,
      hLoc (P.vertex 0) k (P.leftLabels D), hLoc (P.vertex 1) k (P.centerLabels D),
      hLoc (P.vertex 2) k (P.rightLabels D), P.leftLabels_apply_global, P.centerLabels_apply_global,
      P.rightLabels_apply_global]
    ring
  change (∑ k, ∏ v : d.Remaining, F v k) = _
  rw [← (P.bondLabels D).symm.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hProd, Equiv.apply_symm_apply]

end SeedGraphPath

end PEPSProofs.ReadoutBorn

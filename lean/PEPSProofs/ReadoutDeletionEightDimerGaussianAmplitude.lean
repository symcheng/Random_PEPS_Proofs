import PEPSProofs.ReadoutDeletionEightDimerGaussianRegisters
import PEPSProofs.ReadoutDeletionEightDimerActiveGram
import PEPSProofs.ReadoutModel

/-! The actual two-site cut amplitude in the closed, open and shared
Gaussian registers. -/

open Matrix QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

omit [DecidableRel G.Adj] in
private theorem splitEndpoint_eq_restricted (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (D : ℕ) (b : P.outside.BoundaryEdge → Fin D) :
    let cs := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∈ S) D (splitDimerBoundary S D b).1
    let os := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∉ S) D (splitDimerBoundary S D b).2
    P.splitEndpoint 0 S D (fun e ↦ b e.val) = (cs.1, os.1) ∧
      P.splitEndpoint 1 S D (fun e ↦ b e.val) = (cs.2, os.2) := by
  intro cs os
  have h := P.boundaryPairLabels_restrict S D b
  change (fun e ↦ b e.val, fun e ↦ b e.val) =
    ((P.splitEndpoint 0 S D).symm (cs.1, os.1),
      (P.splitEndpoint 1 S D).symm (cs.2, os.2)) at h
  exact ⟨(P.splitEndpoint 0 S D).eq_symm_apply.mp (congrArg Prod.fst h),
    (P.splitEndpoint 1 S D).eq_symm_apply.mp (congrArg Prod.snd h)⟩

/-- The inside active amplitude carries exactly one shared Gaussian
sum. The factor 1/4 combines the two trace normalizations and the two
circular-Gaussian coordinate scales. -/
theorem activeCutAmplitude_gaussian_dimer (P : ReadoutGraphDimer G)
    {D : ℕ} (S : Finset P.outside.BoundaryEdge) (x : gaussianGraphSamples G D 2)
    (q : ℝ) (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none)
    (U : Finset V) (hU : P.sites ⊆ U) (u v : Fin 2) (b : P.outside.BoundaryEdge → Fin D) :
    let cs := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∈ S) D (splitDimerBoundary S D b).1
    let os := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∉ S) D (splitDimerBoundary S D b).2
    let gx := P.dimerEndpointGaussian 0 S D (x (P.vertex 0).val)
    let gy := P.dimerEndpointGaussian 1 S D (x (P.vertex 1).val)
    P.activeCutAmplitude (weightedRows (gaussianGraphRows x) (effectWeight q h)) U (u, v)
      (b ∘ (seedBoundaryEquiv P.sites).symm) =
      (4 : ℂ)⁻¹ * ∑ k : Fin D, gx (os.1, (u, cs.1), k) * gy (os.2, (v, cs.2), k) := by
  intro cs os gx gy
  rw [activeCutAmplitude, Matrix.submatrix_apply, id_eq, P.cutAmplitude_active_dimer _ U hU]
  have hA (s : Fin 2) (j : SiteIndex G D P.left) :
      weightedRows (gaussianGraphRows x) (effectWeight q h) P.left s j =
        gaussianGraphRows x P.left s j := by
    norm_num [weightedRows, effectWeight, hL]
  have hB (s : Fin 2) (j : SiteIndex G D P.right) :
      weightedRows (gaussianGraphRows x) (effectWeight q h) P.right s j =
        gaussianGraphRows x P.right s j := by
    norm_num [weightedRows, effectWeight, hR]
  have hLeft (k : P.inside.InternalEdge → Fin D) :
      gaussianGraphRows x P.left u
          (P.inside.cutAtSite (P.vertex 0) k (b ∘ (seedBoundaryEquiv P.sites).symm)) =
        (Real.sqrt 2 : ℂ)⁻¹ * gx (os.1, (u, cs.1), P.bondLabels D k) := by
    have hh := P.dimerEndpointGaussian_cutCoordinate 0 S D x u k b
    dsimp only at hh
    change gaussianGraphRows x P.left u _ = _ at hh
    rw [(P.splitEndpoint_eq_restricted S D b).1] at hh
    exact hh
  have hRight (k : P.inside.InternalEdge → Fin D) :
      gaussianGraphRows x P.right v
          (P.inside.cutAtSite (P.vertex 1) k (b ∘ (seedBoundaryEquiv P.sites).symm)) =
        (Real.sqrt 2 : ℂ)⁻¹ * gy (os.2, (v, cs.2), P.bondLabels D k) := by
    have hh := P.dimerEndpointGaussian_cutCoordinate 1 S D x v k b
    dsimp only at hh
    change gaussianGraphRows x P.right v _ = _ at hh
    rw [(P.splitEndpoint_eq_restricted S D b).2] at hh
    exact hh
  have hSq : ((Real.sqrt 2 : ℂ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  apply Eq.trans (Finset.mul_sum _ _ _)
  apply Eq.trans (Finset.sum_congr rfl fun k _ ↦
    congrArg (fun z : ℂ ↦ (2 : ℂ)⁻¹ * z)
      (congrArg₂ (· * ·) ((hA u _).trans (hLeft k)) ((hB v _).trans (hRight k))))
  rw [← (P.bondLabels D).symm.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  linear_combination
    ((2 : ℂ)⁻¹ * gx (os.1, (u, cs.1), k) * gy (os.2, (v, cs.2), k)) * hSq

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

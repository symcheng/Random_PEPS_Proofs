import PEPSProofs.AmplitudeFinitePowersTrace
import PEPSProofs.FrontierGraphCut

/-! Rank-one identity and deterministic purity-to-distance bounds on actual p = 1 PEPS cuts. -/

noncomputable section

open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace PEPSProofs.AmplitudeFinitePowers

open FrontierFive
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} (c : Cut G) (T : SiteRows G D 1) {U : Finset V}

def openAmplitude (b : c.BoundaryEdge → Fin D) : ℂ :=
  ∑ η : c.InternalEdge → Fin D, ∏ v : c.Remaining, T v.val 0 (c.cutAtSite v η b)

theorem full_cut_gram (hu : ∀ v : c.Remaining, v.val ∈ U) :
    c.cutGram T U = Matrix.vecMulVec (fun b ↦ conj (openAmplitude c T b)) (openAmplitude c T) := by
  ext b b'
  rw [c.cutGram_apply, Matrix.vecMulVec_apply, mul_comm]
  simp only [openAmplitude, map_sum, map_prod, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [activityOperators, hu v, activeGram]

theorem full_cut_gram_sq (hu : ∀ v : c.Remaining, v.val ∈ U) :
    c.cutGram T U * c.cutGram T U = (c.cutGram T U).trace • c.cutGram T U := by
  rw [full_cut_gram c T hu, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm (openAmplitude c T)]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem full_cut_projection (hu : ∀ v : c.Remaining, v.val ∈ U)
    (ht : (c.cutGram T U).trace ≠ 0) :
    c.cutState T U * c.cutState T U = c.cutState T U := by
  rw [Cut.cutState, smul_mul_assoc, mul_smul_comm, full_cut_gram_sq c T hu,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]

def splitState (U : Finset V) :=
  (c.cutState T U).submatrix c.splitBoundary.symm c.splitBoundary.symm

theorem split_cut_distance (hu : ∀ v : c.Remaining, v.val ∈ U)
    (ht : (c.cutGram T U).trace ≠ 0) :
    letI : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
    let ρ := splitState c T U
    2 * (1 - purity (c.selectedState T U)) ≤ 2 * Matrix.traceDistance ρ (independentMarginals ρ) ∧
      2 * Matrix.traceDistance ρ (independentMarginals ρ) ≤ 2 := by
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  apply two_hole_distance ((c.cutState_posSemidef T U).submatrix c.splitBoundary.symm)
  · rw [Matrix.trace_submatrix_equiv, c.cutState_trace T U ht]
  · rw [Matrix.submatrix_mul_equiv, full_cut_projection c T hu ht]

theorem last_cut_distance {S : Finset V} (hu : ∀ v : c.Remaining, v.val ∈ U)
    (ht : (c.cutGram T U).trace ≠ 0) (hs : (c.cutGram T S).trace ≠ 0) :
    2 * (1 - Real.sqrt (purity (c.cutState T S))) ≤
        2 * Matrix.traceDistance (c.cutState T U) (c.cutState T S) ∧
      2 * Matrix.traceDistance (c.cutState T U) (c.cutState T S) ≤ 2 := by
  exact prefix_distance (c.cutState_posSemidef T U) (c.cutState_posSemidef T S)
    (c.cutState_trace T U ht) (c.cutState_trace T S hs) (full_cut_projection c T hu ht)

end PEPSProofs.AmplitudeFinitePowers

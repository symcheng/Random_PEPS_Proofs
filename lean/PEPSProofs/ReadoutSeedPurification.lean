import PEPSProofs.ReadoutSeedCutNorm
import QICLean.Algebra.MatrixAux

/-! The actual exterior cut amplitude, divided by the square root of its
Gram trace, is the unit boundary purification for the initial seed. -/

open ManyBody (Edge)
open scoped BigOperators ComplexOrder Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

def seedExteriorVector (c : FrontierFive.Cut G) (A : SiteRows G D p) (U : Finset V) :
    EuclideanSpace ℂ ((c.BoundaryEdge → Fin D) × c.CutRows D p) :=
  WithLp.toLp 2 fun j ↦ c.cutAmplitude A U j.2 j.1

def seedExteriorUnit (c : FrontierFive.Cut G) (A : SiteRows G D p) (U : Finset V) :
    EuclideanSpace ℂ ((c.BoundaryEdge → Fin D) × c.CutRows D p) :=
  (Real.sqrt ((c.cutGram A U).trace.re))⁻¹ • seedExteriorVector c A U

theorem seedExteriorVector_norm_sq (c : FrontierFive.Cut G) (A : SiteRows G D p) (U : Finset V) :
    ‖seedExteriorVector c A U‖ ^ 2 = (c.cutGram A U).trace.re := by
  rw [seedExteriorVector, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, cutGram,
    Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq]

theorem seedExteriorUnit_norm (c : FrontierFive.Cut G) (A : SiteRows G D p) (U : Finset V)
    (h : 0 < (c.cutGram A U).trace.re) : ‖seedExteriorUnit c A U‖ = 1 := by
  have hn : ‖seedExteriorVector c A U‖ = Real.sqrt (c.cutGram A U).trace.re := by
    rw [← seedExteriorVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [seedExteriorUnit, norm_smul, hn, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']

theorem seedExteriorUnit_scale (c : FrontierFive.Cut G) (A : SiteRows G D p) (U : Finset V)
    (h : 0 < (c.cutGram A U).trace.re) (b : c.BoundaryEdge → Fin D) (s : c.CutRows D p) :
    c.cutAmplitude A U s b = (Real.sqrt ((c.cutGram A U).trace.re) : ℂ) * seedExteriorUnit c A U (b, s) := by
  have hm : (Real.sqrt ((c.cutGram A U).trace.re) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne'
  change _ = (Real.sqrt ((c.cutGram A U).trace.re) : ℂ) *
    (((Real.sqrt ((c.cutGram A U).trace.re))⁻¹ : ℝ) • c.cutAmplitude A U s b)
  rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

theorem seedCut_partialContraction_unitBoundary (A : SiteRows G D p) (U S : Finset V)
    (h : 0 < ((seedCut (G := G) S).cutGram A U).trace.re) :
    partialContraction A U =
      ((seedCut (G := G) S).cutGram A U).trace.re *
        (∑ σ : (v : V) → Fin p ⊕ SiteIndex G D v, Complex.normSq
          (∑ b : (seedCut (G := G) S).BoundaryEdge → Fin D,
            (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
              seedExteriorUnit (seedCut (G := G) S) A U (b, fun v ↦ σ v.val))) /
        (D : ℝ) ^ Fintype.card (Edge G) := by
  rw [seedCut_partialContraction_amplitude A U S]
  let c := seedCut (G := G) S
  let ρ := (c.cutGram A U).trace.re
  let s := Real.sqrt ρ
  have hs : Complex.normSq (s : ℂ) = ρ := by
    rw [Complex.normSq_ofReal, ← pow_two]
    exact Real.sq_sqrt h.le
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hSum : (∑ b : c.BoundaryEdge → Fin D,
        (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
          c.cutAmplitude A U (fun v ↦ σ v.val) b) =
      (s : ℂ) * ∑ b : c.BoundaryEdge → Fin D,
        (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
          seedExteriorUnit c A U (b, fun v ↦ σ v.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [seedExteriorUnit_scale c A U h b]
    ring
  rw [hSum, map_mul, hs]

end PEPSProofs.ReadoutBorn

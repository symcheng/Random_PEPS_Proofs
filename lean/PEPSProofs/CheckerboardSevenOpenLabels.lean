import PEPSProofs.CheckerboardSevenOpenProduct
import PEPSProofs.ReadoutDeletionEightDimerPurifiedState

/-! Normalized graph kernel and its open coordinates at an arbitrary refreshed set. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)
open scoped Kronecker MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {C : Finset V}

local instance closedLabels (S : Finset (seedCut (G := G) C).BoundaryEdge) :
    Fintype {e : (seedCut (G := G) C).BoundaryEdge // e ∈ S} := Subtype.fintype _

local instance openLabels (S : Finset (seedCut (G := G) C).BoundaryEdge) :
    Fintype {e : (seedCut (G := G) C).BoundaryEdge // e ∉ S} := Subtype.fintype _

def reorder (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) :
    ClosedBoundary S D × OpenBoundary S D ≃ ((seedCut (G := G) Cᶜ).BoundaryEdge → Fin D) :=
  (splitDimerBoundary S D).symm.trans (Equiv.arrowCongr (seedBoundaryEquiv C) (Equiv.refl _))

def labels (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ)
    (k : ClosedBoundary S D) (b : OpenBoundary S D) :=
  reorder S D (k, b)

omit [DecidableRel G.Adj] in
theorem labels_open (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (e : {e : (seedCut (G := G) C).BoundaryEdge // e ∉ S})
    (k : ClosedBoundary S D) (b : OpenBoundary S D) :
    labels S D k b (seedBoundaryEquiv C e.val) = b e := by
  have he := congrFun (congrArg Prod.snd ((splitDimerBoundary S D).apply_symm_apply (k, b))) e
  simpa [labels, reorder] using
    (show (splitDimerBoundary S D).symm (k, b) e.val = b e from he)

local instance labelPair (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) :
    Fintype (OpenBoundary S D × OpenBoundary S D) := instFintypeProd _ _

local instance labelOutput (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) :
    Fintype (ClosedBoundary S D × (seedCut (G := G) Cᶜ).CutRows D 2) := instFintypeProd _ _

def denominator (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) : ℝ :=
  (D : ℝ) ^ S.card * (D : ℝ) ^ Fintype.card (seedCut (G := G) Cᶜ).InternalEdge

def testKernel (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ)
    (w : V → Fin 2 → ℝ) (U : Finset V) :=
  kernel (seedCut (G := G) Cᶜ) (labels S D) (Real.sqrt (denominator S D) : ℂ)⁻¹ w U

theorem test_product (S : Finset (seedCut (G := G) C).BoundaryEdge) (hD : 0 < D)
    (w : V → Fin 2 → ℝ) (U : Finset V) {r : ℝ} (hr : 1 ≤ r) {M : ℝ≥0∞}
    (hM : ∀ b, columnMoment (gaussianGraphLaw G D 2) (testKernel S D w U) r b ≤ M)
    (ψ : Input (OpenBoundary S D) (OpenBoundary S D)) (hψ : ‖ψ‖ = 1) :
    moment (gaussianGraphLaw G D 2) (testKernel S D w U) r ψ ≤ M := by
  let : NeZero D := ⟨hD.ne'⟩
  exact graph_product (labels S D) (fun e : {e : (seedCut (G := G) C).BoundaryEdge // e ∉ S} ↦ seedBoundaryEquiv C e.val)
    (fun e b ↦ b e) (labels_open S) (fun _ _ h ↦ funext h)
    _ w U hr hM ψ hψ

theorem scale_energy {B R O K : Type*} [Fintype B] [Fintype R] [Fintype O] [Fintype K]
    (d : ℝ) (hd : 0 ≤ d) (A : Matrix O (K × B) ℂ) (ψ : Input B R) :
    energy (fun o : K × O ↦ fun b ↦ (Real.sqrt d : ℂ)⁻¹ * A o.2 (o.1, b)) ψ =
      (∑ k, ∑ o, ∑ r, ‖∑ b, ψ (b, r) * A o (k, b)‖ ^ 2) / d := by
  rw [energy_eq, Fintype.sum_prod_type]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun o _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [mul_left_comm _ (Real.sqrt d : ℂ)⁻¹, ← Finset.mul_sum]
  rw [norm_mul, mul_pow, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hd, div_eq_inv_mul]

theorem kernel_energy (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2)
    (ψ : Input (OpenBoundary S D) (OpenBoundary S D)) :
    energy (testKernel S D w U z) ψ =
      (∑ k, ∑ o, ∑ r, ‖∑ b, ψ (b, r) * (seedCut (G := G) Cᶜ).cutAmplitude
        (weightedRows (gaussianGraphRows z) w) U o (reorder S D (k, b))‖ ^ 2) /
          denominator S D := by
  let A := (seedCut (G := G) Cᶜ).cutAmplitude (weightedRows (gaussianGraphRows z) w) U
  exact scale_energy (denominator S D) (by unfold denominator; positivity)
    (A.submatrix id (reorder S D)) ψ

end PEPSProofs.ReadoutBorn.SevenBoundary

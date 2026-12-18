import PEPSProofs.CheckerboardSevenSpliceMark

/-! Reindex the emitted vector and pass it into the actual marked frontier. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {E F J O : Type*} [Fintype E] [Fintype F] [Fintype J] [Fintype O]

def carry (e : E ≃ F) (v : Input E J) : Input F J :=
  WithLp.toLp 2 fun z ↦ v (e.symm z.1,z.2)

theorem carry_norm (e : E ≃ F) (v : Input E J) : ‖carry e v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← (e.symm.prodCongr (Equiv.refl J)).sum_comp]
  rfl

theorem carry_energy (e : E ≃ F) (A : O → E → ℂ) (C : O → F → ℂ)
    (h : ∀ o i, C o (e i) = A o i) (v : Input E J) :
    energy A v = energy C (carry e v) := by
  rw [energy_eq, energy_eq]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← e.sum_comp (fun i ↦ carry e v (i,j) * C o i)]
  simp only [carry, PiLp.toLp_apply, Equiv.symm_apply_apply, h]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}
  {M P Q : Type*} [Fintype M] [Fintype P] [Fintype Q]

attribute [local instance] looseIndices

omit [Fintype M] [Fintype Q] in
theorem carry_entry (hd : Disjoint R S) (a : Seam G R S)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (o : (M × (RegionCut G S).CutRows D 2) × Q) (μ : SeamLabels G R S D) :
    frontier (others a) (mark a H) φ t w U z o (sortBonds hd a D μ) =
      receiving R S H φ t w U z o μ := by
  unfold frontier receiving hold kernel
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [overlay_sorted]

theorem carry_moment (hd : Disjoint R S) (a : Seam G R S)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (v : Input (SeamLabels G R S D) J) :
    moment (gaussianGraphLaw G D 2) (kernel (RegionCut G S) (port (feed R S H)) t w U) r (attach φ v) =
      moment (gaussianGraphLaw G D 2) (frontier (others a) (mark a H) φ t w U) r
        (carry (sortBonds hd a D) v) := by
  rw [← hold_moment]
  exact lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r)
    (carry_energy (sortBonds hd a D) _ _ (carry_entry hd a H φ t w U z) v)

variable {K B : Type*} [Fintype K] [Fintype B]

theorem marked_union [NeZero D] (hd : Disjoint R S) (a : Seam G R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) =
      ∫⁻ x, moment (gaussianGraphLaw G D 2) (frontier (others a) (mark a H) φ t w U) r
        (carry (sortBonds hd a D) (launch R S L s w U ψ x)) ∂gaussianGraphLaw G D 2 := by
  refine (kernel_union_moment hd L H s t w U r ψ φ).trans ?_
  exact lintegral_congr fun x ↦ carry_moment hd a H φ t w U r (launch R S L s w U ψ x)

end PEPSProofs.ReadoutBorn.SevenBoundary

import PEPSProofs.CheckerboardSevenSplicePermute

/-! A block sending no retained direction can pass all pending inputs through unchanged. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}
  {M P Q J : Type*}
  [Fintype M] [Fintype P] [Fintype Q] [Fintype J]

theorem receiving_unit [NeZero D] (hd : Disjoint R S)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (v : Input (SeamLabels G R S D) J) (hv : ‖v‖ = 1) :
    moment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r v ≤
      columnMoment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r (fun _ ↦ 0) := by
  refine moment_le_columns _ _ _ _ (fun (e : Seam G R S) μ ↦ μ e)
    (fun _ _ h ↦ funext h) ?_ ?_ v hv
  · intro e ψ hψ
    exact hold_split hφ (outgoing hd e) (port (feed R S H)) (fun μ : SeamLabels G R S D ↦ μ e)
      (fun m μ p ↦ outgoing_value hd H m μ p e) t w U hr ψ hψ
  intro μ
  exact (receiving_same R S H φ t w U μ _ r).le

theorem receiving_cost [NeZero D] (hd : Disjoint R S)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r) (v : Input (SeamLabels G R S D) J) :
    moment (gaussianGraphLaw G D 2) (kernel (RegionCut G S) (port (feed R S H)) t w U) r (attach φ v) ≤
      readoutInverseEnergy r (‖v‖ ^ 2) * columnMoment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r (fun _ ↦ 0) := by
  rw [← hold_moment]
  have hm := receiving_measurable R S H φ t w U
  exact moment_cost hm hr (column_nonzero hm _ hr)
    (receiving_unit hd H φ t w U hφ hr) v

omit [Fintype J] in
theorem receiving_zero [NeZero D] (R S : Finset V)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hH : ∀ m p, plug (R := R) (S := S) (fun _ ↦ 0) (H m p) = H m p) (r : ℝ) :
    columnMoment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r (fun _ ↦ 0) =
      moment (gaussianGraphLaw G D 2) (kernel (RegionCut G S) (port H) t w U) r φ := by
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  rw [energy_eq, Fintype.sum_prod_type]
  simp only [receiving, hold, kernel, port, feed, hH]

variable {K B : Type*} [Fintype K] [Fintype B]

def blockCost (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) (ψ : Input B J) :=
  ∫⁻ x, readoutInverseEnergy r (‖launch R S L s w U ψ x‖ ^ 2) ∂gaussianGraphLaw G D 2

/-- The left block consumes ψ and keeps all its closed outputs. No leg needs
to be sent to the right block. The remaining input φ need not factor. -/
theorem drop_block [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    {r : ℝ} (hr : 1 ≤ r) (ψ : Input B J) (φ : Input P Q) (hφ : ‖φ‖ = 1)
    (hH : ∀ m p, plug (R := R) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) ≤
      blockCost R S L s w U r ψ * moment (gaussianGraphLaw G D 2) (kernel (RegionCut G S) (port H) t w U) r φ := by
  have hm := (measurable_readoutInverseEnergy r).comp
    ((launch_measurable R S L s w U ψ).norm.pow_const 2)
  rw [kernel_union_moment hd, ← receiving_zero R S H φ t w U hH r, blockCost]
  refine le_trans ?_ (lintegral_mul_const _ hm).le
  exact lintegral_mono fun x ↦ receiving_cost hd H φ t w U hφ hr (launch R S L s w U ψ x)

end PEPSProofs.ReadoutBorn.SevenBoundary

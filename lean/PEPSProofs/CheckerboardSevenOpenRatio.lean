import PEPSProofs.CheckerboardSevenOpenPairing

/-! From deterministic open columns to the actual conditional deletion moment. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)
open scoped Kronecker MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {C : Finset V}

attribute [local instance] closedLabels openLabels labelPair labelOutput

theorem kernel_inside (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (w : V → Fin 2 → ℝ) (U : Finset V) (x y : gaussianGraphSamples G D 2)
    (hxy : ∀ v ∈ C, x v = y v) : testKernel S D w U x = testKernel S D w U y := by
  let d := seedCut (G := G) Cᶜ
  have he : d.cutAmplitude (weightedRows (gaussianGraphRows x) w) U =
      d.cutAmplitude (weightedRows (gaussianGraphRows y) w) U := by
    refine d.cutAmplitude_congr ?_ (fun _ ↦ Iff.rfl)
    intro v
    have hv : v.val ∈ C := by
      have hn : v.val ∉ Cᶜ := v.property
      simpa using hn
    funext p i
    simp only [weightedRows, gaussianGraphRows, hxy v.val hv]
  funext o b
  unfold testKernel kernel
  rw [he]

/-- The remaining input concerns deterministic labels only. No boundary state,
exterior tensor, past sample or choice of purification enters the bound. -/
def Columns (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (r : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ b, columnMoment (gaussianGraphLaw G D 2) (testKernel S D (effectWeight q h) U) r b ≤ M

theorem conditional_energy (S : Finset (seedCut (G := G) C).BoundaryEdge) (hD : 0 < D)
    {q : ℝ} {h : V → Option (Fin 2)} {U : Finset V} {r : ℝ} (hr : 1 ≤ r) {M : ℝ≥0∞}
    (hM : Columns S D q h U r M)
    (ψ : Input (OpenBoundary S D) (OpenBoundary S D)) (hψ : ‖ψ‖ = 1)
    (y : ReadoutCutOutside G D C) :
    (∫⁻ x, readoutInverseEnergy r (energy (testKernel S D (effectWeight q h) U
      ((readoutCutIso G D C).symm (x, y))) ψ) ∂readoutCutInsideLaw G D C) ≤ M := by
  let A := testKernel S D (effectWeight q h) U
  have hm : ∀ o b, Measurable (fun z ↦ A z o b) :=
    kernel_measurable (labels S D) _ _ _
  have hi (x z : gaussianGraphSamples G D 2) (hx : ∀ v ∈ C, x v = z v) :
      readoutInverseEnergy r (energy (A x) ψ) = readoutInverseEnergy r (energy (A z) ψ) := by
    unfold A
    rw [kernel_inside S _ _ x z hx]
  exact (readoutCut_inside_integral_eq C _ (measurable_inverse hm ψ r) hi y).trans_le
    (test_product S hD _ _ hr hM ψ hψ)

/-- The exterior reduction in the D=7 proof, on a general finite graph. The result
is the actual refreshed ratio for a prescribed history, including sharp measurements.
The only analytic input left here is the inverse moment for each pure column. -/
theorem ratio_of_columns (S : Finset (seedCut (G := G) C).BoundaryEdge) (hD : 0 < D)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {h : V → Option (Fin 2)} {U : Finset V}
    (hc : Closed S U) {r : ℝ} (hr : 1 ≤ r) {M : ℝ≥0∞} (hM : Columns S D q h U r M) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) r M := by
  apply Filter.Eventually.of_forall
  intro y
  let e := readoutCutIso G D C
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hn : ∃ x : ReadoutCutInside G D C,
      deletionContraction q h (U \ C) (e.symm (x, y)) ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hn
    obtain ⟨ψ, hψ, he⟩ := fixed_exterior S hD hq hq₁ h U hc (e.symm (x₀, y)) hx₀
    refine (lintegral_mono ?_).trans (conditional_energy S hD hr hM ψ hψ y)
    intro x
    have hz (v : V) (hv : v ∉ C) : e.symm (x, y) v = e.symm (x₀, y) v :=
      (readoutCutIso_symm_outside C x y ⟨v, hv⟩).trans
        (readoutCutIso_symm_outside C x₀ y ⟨v, hv⟩).symm
    change ENNReal.ofReal (deletionContraction q h (U \ C) (e.symm (x, y)) /
      deletionContraction q h U (e.symm (x, y))) ^ r ≤ _
    rw [← inv_div, he _ hz]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_inv_le hr₀.le
  have hz (x : ReadoutCutInside G D C) :
      deletionContraction q h (U \ C) ((readoutCutIso G D C).symm (x, y)) = 0 :=
    by_contra fun hne ↦ hn ⟨x, hne⟩
  simp [deletionForwardRatio, hz, ENNReal.zero_rpow_of_pos hr₀]

end PEPSProofs.ReadoutBorn.SevenBoundary

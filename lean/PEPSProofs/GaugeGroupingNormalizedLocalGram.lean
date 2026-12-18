import PEPSProofs.GaugeGroupingNormalizedRecords
import PEPSProofs.GaugeGroupingNativeColumnPerturbation

/-! From the coherent and normalized reference estimates to the actual recorded Gram inequality. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The common error radius and the least singular value of a normalized reference
give the comparison with the unnormalized recorded Gram of an arbitrary gauge. -/
theorem regionalPhysicalMatrix_recordedGram_of_reference {d k : ℕ} [NeZero d]
    {P : V → Type*} [∀ v, Fintype (P v)]
    (R : Finset V) (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z₀ : Fin k → Fin d)
    (A A₀ : (v : V) → (IncidentEdge Γ v → Fin d) → P v → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcoh₀ : regionalPhysicalMatrix R (fun _ ↦ 1) A₀ = 0)
    (hcoh : ‖regionalPhysicalMatrix R (fun _ ↦ 1) A - regionalPhysicalMatrix R (fun _ ↦ 1) A₀‖ ≤ δ/4)
    (hrec : ‖regionalPhysicalMatrix R (normalizedWireRecords b G z₀) A -
        regionalPhysicalMatrix R (normalizedWireRecords b G z₀) A₀‖ ≤ δ/4)
    (hmin : ∀ x, δ*‖x‖ ≤ ‖(regionalPhysicalMatrix R (normalizedWireRecords b G z₀) A₀).toEuclideanLin x‖) :
    (2 : ℂ) • ((regionalPhysicalMatrix R (fun _ ↦ 1) A)ᴴ * regionalPhysicalMatrix R (fun _ ↦ 1) A) ≤
      ∑ z, (regionalPhysicalMatrix R (wireRecordProjectors b G z) A)ᴴ *
        regionalPhysicalMatrix R (wireRecordProjectors b G z) A := by
  classical
  let C := regionalPhysicalMatrix R (fun _ ↦ 1) A
  let T := regionalPhysicalMatrix R (normalizedWireRecords b G z₀) A
  let T₀ := regionalPhysicalMatrix R (normalizedWireRecords b G z₀) A₀
  let B z := regionalPhysicalMatrix R (wireRecordProjectors b G z) A
  obtain ⟨c,hc,hBc⟩ := regionalPhysicalMatrix_wireRecordProjectors_scale R b G z₀ A
  have hC : ‖C‖ ≤ δ/4 := by simpa only [hcoh₀, sub_zero] using hcoh
  apply localGram_le_sum_of_uniform_bound C B z₀
  intro x
  have hnorm : ‖T.toEuclideanLin.toContinuousLinearMap - T₀.toEuclideanLin.toContinuousLinearMap‖ ≤ δ/4 := by
    rw [Matrix.l2_opNorm_def, map_sub] at hrec
    exact hrec
  have hh := two_coherentNormSq_le_recorded C.toEuclideanLin.toContinuousLinearMap
    T.toEuclideanLin.toContinuousLinearMap T₀.toEuclideanLin.toContinuousLinearMap hδ hC hnorm hmin c hc x
  change 2 * ‖C.toEuclideanLin x‖ ^ 2 ≤ ‖(B z₀).toEuclideanLin x‖ ^ 2
  rw [show B z₀ = c • T from hBc, map_smul]
  exact hh

end PEPSProofs.GaugeGrouping

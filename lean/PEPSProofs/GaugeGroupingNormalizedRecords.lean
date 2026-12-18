import PEPSProofs.GaugeGroupingGlobalSign
import PEPSProofs.GaugeGroupingLocalGram

/-! Normalize arbitrary invertible gauges before applying operator bounds, then restore their exact scales. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem opNorm_wireRecordProjector_ge_one {d k : ℕ} [NeZero d]
    (b : Fin k ↪ Edge Γ) (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (z : Fin k → Fin d) (e : Edge Γ) : 1 ≤ ‖wireRecordProjectors b G z e‖ := by
  classical
  unfold wireRecordProjectors selectedGaugeProjectors
  split
  · change 1 ≤ ‖(gaugeCoordinateProjection (G e) _).toEuclideanLin.toContinuousLinearMap‖
    rw [opNorm_gaugeCoordinateProjection]
    exact one_le_norm_gaugeCoordinateProjection _ _
  · rw [norm_one]

/-- Each inserted matrix is divided by its own Euclidean operator norm. -/
noncomputable def normalizedWireRecords {d k : ℕ} (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin k → Fin d) :
    Edge Γ → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ ((‖wireRecordProjectors b G z e‖ : ℂ)⁻¹) • wireRecordProjectors b G z e

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Normalized records have norm one, including the unchanged identity bonds. -/
theorem norm_normalizedWireRecords {d k : ℕ} [NeZero d] (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin k → Fin d) (e : Edge Γ) :
    ‖normalizedWireRecords b G z e‖ = 1 := by
  have hpos : 0 < ‖wireRecordProjectors b G z e‖ :=
    zero_lt_one.trans_le (opNorm_wireRecordProjector_ge_one b G z e)
  rw [normalizedWireRecords, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- A bond absent from the selection still has its ordinary identity contraction. -/
theorem normalizedWireRecords_eq_one_of_off_cut {d k : ℕ} [NeZero d] (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin k → Fin d) (e : Edge Γ)
    (he : e ∉ Set.range b) : normalizedWireRecords b G z e = 1 := by
  classical
  have h : e ∉ Finset.univ.map b := by
    intro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
    exact he ⟨i,hi⟩
  unfold normalizedWireRecords wireRecordProjectors selectedGaugeProjectors
  rw [dite_eq_right h, norm_one]
  simp

/-- Scaling the bond matrices scales the whole physical map by their product. -/
theorem regionalPhysicalMatrix_mul_bondScalars {X : Type*} [Fintype X] [DecidableEq X] {P : V → Type*}
    (R : Finset V) (K : Edge Γ → Matrix X X ℂ) (s : Edge Γ → ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    regionalPhysicalMatrix R (fun e ↦ s e • K e) A =
      (∏ e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}, s e.val) • regionalPhysicalMatrix R K A := by
  ext σ θ
  unfold regionalPhysicalMatrix graphOpenInsertedRegion
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    mul_assoc, Finset.mul_sum]

/-- Restoring the original arbitrary invertible gauge multiplies the recorded map
by the product of the norms of all internal projectors, a real number at least one. -/
theorem regionalPhysicalMatrix_wireRecordProjectors_scale {d k : ℕ} [NeZero d] {P : V → Type*}
    (R : Finset V) (b : Fin k ↪ Edge Γ) (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin k → Fin d)
    (A : (v : V) → (IncidentEdge Γ v → Fin d) → P v → ℂ) :
    ∃ c : ℂ, 1 ≤ ‖c‖ ∧ regionalPhysicalMatrix R (wireRecordProjectors b G z) A =
      c • regionalPhysicalMatrix R (normalizedWireRecords b G z) A := by
  let s (e : Edge Γ) : ℂ := ‖wireRecordProjectors b G z e‖
  have h (e : Edge Γ) : 1 ≤ ‖s e‖ := by
    unfold s
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact opNorm_wireRecordProjector_ge_one b G z e
  refine ⟨∏ e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}, s e.val, ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.one_le_prod₀ fun e _ ↦ h e.val
  · rw [← regionalPhysicalMatrix_mul_bondScalars]
    congr 1
    funext e
    have hs : s e ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (h e)))
    change wireRecordProjectors b G z e = s e • (s e)⁻¹ • wireRecordProjectors b G z e
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

end PEPSProofs.GaugeGrouping

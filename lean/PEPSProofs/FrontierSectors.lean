import QICLean.Analysis.TraceDistance
import QICLean.Analysis.RectangularTraceNormTruncation
import PEPSProofs.FrontierReadout
import PEPSProofs.FrontierMatrixSectors

/-!
# Orthogonal splitting of bond-five frontier legs

The identity sector for one leg is the partial trace lifted with `I/5`.
Its squared Hilbert--Schmidt weight is exactly `1/5` times the weight of
the marginal.
-/

open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierSectors

noncomputable section

variable {α : Type*} [Fintype α]

/-- The component of a two-register operator which is constant on the
right identity direction. -/
def rightIdentityPart (A : Matrix (α × Fin 5) (α × Fin 5) ℂ) :
    Matrix (α × Fin 5) (α × Fin 5) ℂ :=
  FrontierMatrixSectors.rightIdentityPart A

/-- The component orthogonal to the right identity direction. -/
def rightTracelessPart (A : Matrix (α × Fin 5) (α × Fin 5) ℂ) :
    Matrix (α × Fin 5) (α × Fin 5) ℂ :=
  FrontierMatrixSectors.rightTracelessPart A

omit [Fintype α] in
theorem partialTraceRight_rightTracelessPart (A : Matrix (α × Fin 5) (α × Fin 5) ℂ) :
    Matrix.partialTraceRight (rightTracelessPart A) = 0 :=
  FrontierMatrixSectors.partialTraceRight_rightTracelessPart A

/-- One orthogonal split, with the exact factor on the smaller marginal. -/
theorem frobenius_sq_split_right (A : Matrix (α × Fin 5) (α × Fin 5) ℂ) :
    ‖A‖ ^ 2 = ‖rightTracelessPart A‖ ^ 2 + (1 / 5 : ℝ) * ‖Matrix.partialTraceRight A‖ ^ 2 :=
  FrontierMatrixSectors.frobenius_sq_split_right A

/-- An ordered register of virtual legs, each of dimension five. -/
abbrev Register := FrontierMatrixSectors.Register 5

abbrev registerFintype (n : ℕ) : Fintype (Register n) :=
  FrontierMatrixSectors.registerFintype 5 n

/-- Squared sector weight for a fixed choice of traceless (`true`) or
identity (`false`) on each leg. A kept leg moves to the spectator register;
an omitted leg is traced out and contributes weight `1/5`. -/
def sectorSquared (n : ℕ) (α : Type u) [Fintype α] (A : Matrix (α × Register n) (α × Register n) ℂ)
    (choose : Fin n → Bool) : ℝ :=
  FrontierMatrixSectors.sectorSquared n α A choose

/-- Squared sector norm after taking the ordinary marginal on omitted legs. -/
def projectedMarginalSquared (n : ℕ) (α : Type u) [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (choose : Fin n → Bool) : ℝ :=
  FrontierMatrixSectors.projectedMarginalSquared n α A choose

export FrontierMatrixSectors (omittedCount)

/-- The precise (5^{-|mathrm{omitted}|}) factor multiplying the projected
norm of each marginal. -/
theorem sectorSquared_eq_projMarginal (n : ℕ) {α : Type u} [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (choose : Fin n → Bool) :
    sectorSquared n α A choose =
      (1 / 5 : ℝ) ^ omittedCount choose * projectedMarginalSquared n α A choose :=
  FrontierMatrixSectors.sectorSquared_eq_projMarginal n A choose

/-- The squared Hilbert--Schmidt norm is the sum over the mutually orthogonal
identity and traceless sector weights. This holds in particular for four
legs with any fixed spectator register. -/
theorem sum_sectorSquared_eq (n : ℕ) {α : Type u} [Fintype α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) :
    (∑ choose : Fin n → Bool, sectorSquared n α A choose) = ‖A‖ ^ 2 :=
  FrontierMatrixSectors.sum_sectorSquared_eq n A

/-- With no spectator degrees of freedom, the all-identity sector is the
square of the total trace, scaled by `5⁻ⁿ`. -/
theorem all_identity_sectorSquared (n : ℕ) {α : Type u} [Fintype α] [Unique α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) :
    sectorSquared n α A (fun _ ↦ false) = (1 / 5 : ℝ) ^ n * ‖A.trace‖ ^ 2 :=
  FrontierMatrixSectors.all_identity_sectorSquared n A

/-- A trace-zero difference has no all-identity component. -/
theorem sum_nonempty_sectorSquared_eq (n : ℕ) {α : Type u} [Fintype α] [Unique α]
    (A : Matrix (α × Register n) (α × Register n) ℂ) (htrace : A.trace = 0) :
    (∑ choose ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false),
      sectorSquared n α A choose) = ‖A‖ ^ 2 :=
  FrontierMatrixSectors.sum_nonempty_sectorSquared_eq n A htrace

theorem register_card (n : ℕ) : Fintype.card (Register n) = 5 ^ n :=
  FrontierMatrixSectors.register_card 5 n

/-- Identifies the four local bond indices with a single index of size 625. -/
def fourLegIndex : Unit × Register 4 ≃ Fin 625 :=
  Fintype.equivOfCardEq (by simp [register_card])

def fourLegMatrix (A : Matrix (Fin 625) (Fin 625) ℂ) :
    Matrix (Unit × Register 4) (Unit × Register 4) ℂ :=
  A.submatrix fourLegIndex fourLegIndex

/-- Exact decomposition used at the initial hole in `fd:thm:fivefull`.
Every marginal is multiplied by `1/5` for each traced-out leg. -/
theorem frobenius_sq_eq_four_leg_sectors (A : Matrix (Fin 625) (Fin 625) ℂ) (htrace : A.trace = 0) :
    ‖A‖ ^ 2 = ∑ choose ∈ (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ ↦ false),
      (1 / 5 : ℝ) ^ omittedCount choose * projectedMarginalSquared 4 Unit (fourLegMatrix A) choose := by
  have htr : (fourLegMatrix A).trace = 0 := by
    rwa [fourLegMatrix, Matrix.trace_submatrix_equiv]
  have h := sum_nonempty_sectorSquared_eq 4 (fourLegMatrix A) htr
  simpa only [sectorSquared_eq_projMarginal, fourLegMatrix, Matrix.frobenius_norm_submatrix_equiv] using
    h.symm

def nonemptyFourSelections : Finset (Fin 4 → Bool) :=
  Finset.univ.erase (fun _ ↦ false)

set_option maxRecDepth 20000 in
private theorem four_sector_weight_sum :
    (∑ choose ∈ nonemptyFourSelections,
      (1 / 5 : ℚ) ^ omittedCount choose * (581 / 1000) ^ (4 - omittedCount choose)) =
      ((581 / 1000 + 1 / 5) ^ 4 - (1 / 5) ^ 4 : ℚ) := by
  decide +kernel

open MeasureTheory in
/-- The original-law mean trace-norm bound follows from the projected
second moments on all nonempty sectors. These are the sector estimates
supplied by the frontier deletion induction. -/
theorem mean_trace_frontier_five_of_sector_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Δ : Ω → Matrix (Fin 625) (Fin 625) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (htrace : ∀ᵐ ω ∂μ, (Δ ω).trace = 0) (t : ℕ)
    (hintegrable : ∀ choose ∈ nonemptyFourSelections,
      Integrable (fun ω ↦ projectedMarginalSquared 4 Unit (fourLegMatrix (Δ ω)) choose) μ)
    (hbound : ∀ choose ∈ nonemptyFourSelections,
      (∫ ω, projectedMarginalSquared 4 Unit (fourLegMatrix (Δ ω)) choose ∂μ) ≤
        4 * (581 / 1000 : ℝ) ^ (4 - omittedCount choose) * (49 / 50 : ℝ) ^ t) :
    (∫ ω, Matrix.traceNorm (Δ ω) ∂μ) ≤ 50 * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) := by
  let a := fun choose : Fin 4 → Bool ↦ (1 / 5 : ℝ) ^ omittedCount choose
  let err := fun choose ω ↦ projectedMarginalSquared 4 Unit (fourLegMatrix (Δ ω)) choose
  have hsum : (fun ω ↦ ‖Δ ω‖ ^ 2) =ᵐ[μ] fun ω ↦
      ∑ choose ∈ nonemptyFourSelections, a choose * err choose ω := by
    filter_upwards [htrace] with ω hω
    exact frobenius_sq_eq_four_leg_sectors (Δ ω) hω
  have hweighted (choose : Fin 4 → Bool) (hchoose : choose ∈ nonemptyFourSelections) :
      Integrable (fun ω ↦ a choose * err choose ω) μ :=
    (hintegrable choose hchoose).const_mul _
  have hsecond : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ :=
    (integrable_finsetSum _ hweighted).congr hsum.symm
  have hcoeff :
      ∑ choose ∈ nonemptyFourSelections, a choose * (581 / 1000 : ℝ) ^ (4 - omittedCount choose) < 1 := by
    have h' :
        ∑ choose ∈ nonemptyFourSelections, a choose * (581 / 1000 : ℝ) ^ (4 - omittedCount choose) =
          ((581 / 1000 + 1 / 5) ^ 4 - (1 / 5) ^ 4 : ℝ) := by
      simpa [a] using congrArg (fun x : ℚ ↦ (x : ℝ)) four_sector_weight_sum
    rw [h']
    norm_num
  have hsq : (∫ ω, ‖Δ ω‖ ^ 2 ∂μ) ≤ 4 * (49 / 50 : ℝ) ^ t := by
    rw [integral_congr_ae hsum, integral_finsetSum _ hweighted]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ choose ∈ nonemptyFourSelections,
          a choose * (4 * (581 / 1000 : ℝ) ^ (4 - omittedCount choose) * (49 / 50 : ℝ) ^ t) :=
        Finset.sum_le_sum fun choose hchoose ↦
          mul_le_mul_of_nonneg_left (hbound choose hchoose) (by dsimp [a]; positivity)
      _ = (4 * (49 / 50 : ℝ) ^ t) *
            ∑ choose ∈ nonemptyFourSelections, a choose * (581 / 1000 : ℝ) ^ (4 - omittedCount choose) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro choose _
        ring
      _ ≤ 4 * (49 / 50 : ℝ) ^ t := by
        exact mul_le_of_le_one_right (by positivity) hcoeff.le
  have hmean := mean_trace_frontier_five μ Δ hΔ hsecond t hsq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 49 / 50)] at hmean
  simpa only [div_eq_mul_inv, one_div, one_mul] using hmean

end

end PEPSProofs.FrontierSectors

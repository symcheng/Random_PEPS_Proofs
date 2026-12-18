import PEPSProofs.GraphPartial

/-! The binary readout model on the same finite graph as the PEPS state.
The two physical rows are expressed in the prescribed measurement basis. -/

open ManyBody (Edge)
open TNLean.PEPS (stateCoeff)
open scoped Matrix BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Probability of a registered report, given the sharp basis outcome. -/
def flipWeight (q : ℝ) (a s : Fin 2) : ℝ :=
  if a = s then 1 - q else q

/-- A partial history puts a trace-one effect at each site, including the
trace effect at unreported sites. -/
def effectWeight (q : ℝ) (h : V → Option (Fin 2)) (v : V) (s : Fin 2) : ℝ :=
  (h v).elim (1 / 2) (fun a ↦ flipWeight q a s)

/-- The unnormalized pointwise Gram of the two rows with arbitrary weights. -/
def weightedGram (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) (v : V) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  Matrix.of fun i j ↦ ∑ s : Fin 2, (w v s : ℂ) * (A v s i * conj (A v s j))

/-- Rescale the two amplitudes so that the standard normalized Gram gives the
weighted insertion. The same rows are used for all histories. -/
def weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) : SiteRows G D 2 :=
  fun v s i ↦ (Real.sqrt (2 * w v s) : ℂ) * A v s i

omit [Fintype V] in
theorem activeGram_weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (hw : ∀ v s, 0 ≤ w v s) (v : V) :
    activeGram (weightedRows A w) v = weightedGram A w v := by
  ext i j
  simp only [activeGram, weightedGram, Matrix.of_apply, Nat.cast_ofNat, weightedRows, map_mul,
    Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hwvs := hw v s
  have hs : (Real.sqrt (2 * w v s) : ℂ) ^ 2 = 2 * (w v s : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * w v s)]
    norm_num
  linear_combination (1 / 2 : ℂ) * (A v s i * conj (A v s j)) * hs


omit [Fintype V] [LinearOrder V] in
theorem effectWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2))
    (v : V) (s : Fin 2) : 0 ≤ effectWeight q h v s := by
  cases hv : h v with
  | none => norm_num [effectWeight, hv]
  | some a =>
      simp only [effectWeight, hv, Option.elim_some, flipWeight]
      split
      · exact sub_nonneg.mpr hq₁
      · exact hq

/-- Identity on the virtual legs of inactive sites. -/
def weightedOperators (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) (U : Finset V) :
    SiteOperators G D :=
  fun v ↦ if v ∈ U then weightedGram A w v else 1

def normalizedContraction (M : SiteOperators G D) : ℝ :=
  (doubleContraction M).re / (D : ℝ) ^ Fintype.card (Edge G)

/-- The partial contraction with explicit diagonal physical weights. -/
def contractWeights (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) (U : Finset V) : ℝ :=
  normalizedContraction (weightedOperators A w U)

/-- The paper's F_h(U), with trace-one readout weights and identity background. -/
def contraction (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V) : ℝ :=
  contractWeights A (effectWeight q h) U

theorem contractWeights_eq_partialContraction (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (hw : ∀ v s, 0 ≤ w v s) (U : Finset V) :
    contractWeights A w U = partialContraction (weightedRows A w) U := by
  have h : weightedOperators A w U = activityOperators (weightedRows A w) U := by
    funext v
    by_cases hv : v ∈ U
    · simp only [weightedOperators, activityOperators, hv, ite_true, activeGram_weightedRows A w hw]
    · simp only [weightedOperators, activityOperators, hv, ite_false]
  rw [contractWeights, normalizedContraction, h, partialContraction]

theorem contraction_eq_partialContraction (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (U : Finset V) :
    contraction A q h U = partialContraction (weightedRows A (effectWeight q h)) U :=
  contractWeights_eq_partialContraction A _ (effectWeight_nonneg hq hq₁ h) U

theorem contraction_nonneg (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (U : Finset V) : 0 ≤ contraction A q h U := by
  rw [contraction_eq_partialContraction A hq hq₁ h U]
  exact partialContraction_nonneg _ _


/-- Fixed physical basis probabilities use the same sharp state coefficients
as the unweighted tensor. -/
theorem stateCoeff_weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) (σ : V → Fin 2) :
    stateCoeff (siteRowsTensor (weightedRows A w)) σ =
      (∏ v, (Real.sqrt (2 * w v (σ v)) : ℂ)) * stateCoeff (siteRowsTensor A) σ := by
  unfold stateCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  exact Finset.prod_mul_distrib

theorem graphSquaredNorm_weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (hw : ∀ v s, 0 ≤ w v s) :
    graphSquaredNorm (weightedRows A w) =
      ∑ σ : V → Fin 2, (∏ v, 2 * w v (σ v)) * Complex.normSq (stateCoeff (siteRowsTensor A) σ) := by
  simp only [graphSquaredNorm, stateCoeff_weightedRows, Complex.normSq_mul, map_prod]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· * Complex.normSq (stateCoeff (siteRowsTensor A) σ)) ?_
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hx := hw x (σ x)
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity)]

end PEPSProofs.ReadoutBorn

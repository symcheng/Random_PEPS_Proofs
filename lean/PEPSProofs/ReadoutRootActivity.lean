import PEPSProofs.ReadoutExteriorDensity
import PEPSProofs.ReadoutRoot

/-! The sharp root insertion after separating out the binary noise factor
in every surviving root activity. -/

open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem normalizedReplicaContraction_update_smul (M : ReplicaOperators G D) (v : V)
    (c : ℂ) (O : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ) :
    normalizedReplicaContraction (Function.update M v (c • O)) =
      c * normalizedReplicaContraction (Function.update M v O) := by
  have h_prod (x y : ReplicaLabels G D) :
      (∏ w, Function.update M v (c • O) w (replicaAtSite w x) (replicaAtSite w y)) =
        c * ∏ w, Function.update M v O w (replicaAtSite w x) (replicaAtSite w y) := by
    let f (w : V) := M w (replicaAtSite w x) (replicaAtSite w y)
    have h_erase (N : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ) :
        (∏ w, Function.update M v N w (replicaAtSite w x) (replicaAtSite w y)) =
          (∏ w ∈ Finset.univ.erase v, f w) * N (replicaAtSite v x) (replicaAtSite v y) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self]
      refine congrArg (· * N (replicaAtSite v x) (replicaAtSite v y)) (Finset.prod_congr rfl fun w hw ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    rw [h_erase, h_erase, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [normalizedReplicaContraction, replicaContraction, h_prod, ← Finset.mul_sum, mul_div_assoc]

private theorem antisymmetric_weightedGram_noise_factor (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (v : V) (a : Fin 2) (hv : h v = none) :
    let M := weightedOperators A (effectWeight q h) Finset.univ v
    let K := weightedGram A (fun _ ↦ flipWeight q a) v
    let K₀ := weightedGram A (fun _ ↦ flipWeight 0 a) v
    replicaTensor K M - replicaTensor M K = ((1 - 2 * q : ℝ) : ℂ) •
      (replicaTensor K₀ M - replicaTensor M K₀) := by
  intro M K K₀
  have hM : M = weightedGram A (fun _ _ ↦ 1 / 2) v := by
    simp [M, weightedOperators, weightedGram, effectWeight, hv]
  have h_sub : K - M = ((1 - 2 * q : ℝ) : ℂ) • (K₀ - M) := by
    rw [hM]
    exact weightedGram_report_sub_trace A q v a
  ext i j
  have h₁ := congrFun (congrFun h_sub i.1) j.1
  have h₂ := congrFun (congrFun h_sub i.2) j.2
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h₁ h₂
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, replicaTensor, Matrix.of_apply]
  linear_combination (M i.2 j.2) * h₁ - (M i.1 j.1) * h₂

/-- Every nonroot effect stays unchanged when the marked insertion is made
sharp. -/
def sharpRootActivity (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) : ℝ :=
  let M := weightedOperators A (effectWeight q h) Finset.univ
  let K₀ := weightedGram A (fun _ ↦ flipWeight 0 a) v
  (normalizedReplicaContraction (replicaActivity M B (S.erase v) v K₀)).re

/-- The exact factor `1 - 2*q` holds separately on each marked root support,
before the absolute value or the Gaussian expectation. -/
theorem rootActivity_eq_sharpRootActivity_factor (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) (hv : h v = none) :
    rootActivity A q h B S v a = (1 - 2 * q) * sharpRootActivity A q h B S v a := by
  unfold rootActivity sharpRootActivity replicaActivity
  dsimp only
  rw [antisymmetric_weightedGram_noise_factor A q h v a hv,
    normalizedReplicaContraction_update_smul, Complex.re_ofReal_mul]

/-- One nonnegative contribution to the stepwise bound, before the common
noise and uniform history factors. -/
def sharpExteriorContribution (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) : ℝ :=
  |sharpRootActivity A q h B S v a| * (exteriorHistoryDensity A q h S *
    ((contraction A q (fun _ ↦ none) (componentExterior G S) /
      contraction A q (fun _ ↦ none) Finset.univ) *
     (contraction A q h (B ∩ componentExterior G S) / contraction A q h B)))

/-- The pointwise triangle bound used before applying conditional
Cauchy–Schwarz separately to each support. -/
theorem resummedActivity_abs_over_denominator_le_sharp (A : SiteRows G D 2) {q : ℝ} (hq : q ≤ 1 / 2)
    (h : V → Option (Fin 2)) (B : Finset V) (v : V) (a : Fin 2) (hv : h v = none)
    (h_pos : ∀ (h' : V → Option (Fin 2)) (U : Finset V), 0 < contraction A q h' U) :
    |resummedActivity A q h B v a| / (contraction A q (fun _ ↦ none) Finset.univ * contraction A q h B) ≤
      (1 - 2 * q) * ∑ S ∈ exteriorRootComponents G B v, sharpExteriorContribution A q h B S v a := by
  have h_den : 0 ≤ contraction A q (fun _ ↦ none) Finset.univ * contraction A q h B :=
    (mul_pos (h_pos _ _) (h_pos _ _)).le
  rw [← abs_of_nonneg h_den, ← abs_div,
    resummedActivity_eq_exteriorDensity_ratios A q h B v a (fun S _ ↦ (h_pos _ _).ne')]
  let W (S : Finset V) := exteriorHistoryDensity A q h S *
    ((contraction A q (fun _ ↦ none) (componentExterior G S) /
      contraction A q (fun _ ↦ none) Finset.univ) *
     (contraction A q h (B ∩ componentExterior G S) / contraction A q h B))
  have hW (S : Finset V) : 0 ≤ W S := by
    unfold W exteriorHistoryDensity
    exact mul_nonneg (div_nonneg (h_pos _ _).le (h_pos _ _).le)
      (mul_nonneg (div_nonneg (h_pos _ _).le (h_pos _ _).le) (div_nonneg (h_pos _ _).le (h_pos _ _).le))
  change |∑ S ∈ exteriorRootComponents G B v, rootActivity A q h B S v a * W S| ≤ _
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun S _ ↦ le_of_eq ?_
  rw [rootActivity_eq_sharpRootActivity_factor A q h B S v a hv,
    abs_mul, abs_mul, abs_of_nonneg (hW S), abs_of_nonneg (show 0 ≤ 1 - 2 * q by linarith)]
  change _ = (1 - 2 * q) * (|sharpRootActivity A q h B S v a| * W S)
  ac_rfl

end PEPSProofs.ReadoutBorn

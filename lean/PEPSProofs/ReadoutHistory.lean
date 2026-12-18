import PEPSProofs.ReadoutModel

/-! The noisy Born distribution is obtained by passing the sharp outcome
through independent binary flips. The normalized contraction computes the
same true-history mass on each tensor realization. -/

open ManyBody (Edge)
open TNLean.PEPS (stateCoeff)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Encode a history with a prescribed set of reported sites. -/
def history (H : Finset V) (h : H → Fin 2) (v : V) : Option (Fin 2) :=
  if hv : v ∈ H then some (h ⟨v, hv⟩) else none

/-- The classical likelihood of a noisy record conditional on a sharp outcome. -/
def likelihood (H : Finset V) (q : ℝ) (h : H → Fin 2) (σ : V → Fin 2) : ℝ :=
  ∏ v : H, flipWeight q (h v) (σ v.1)

/-- Marginal Born law after passing the measured bits through the binary channel. -/
def historyProbability (A : SiteRows G D 2) (q : ℝ) (H : Finset V) (h : H → Fin 2) : ℝ :=
  (∑ σ : V → Fin 2, likelihood H q h σ * Complex.normSq (stateCoeff (siteRowsTensor A) σ)) /
    graphSquaredNorm A

theorem contraction_empty_history (A : SiteRows G D 2) (q : ℝ) (U : Finset V) :
    contraction A q (fun _ ↦ none) U = partialContraction A U := by
  unfold contraction
  rw [contractWeights_eq_partialContraction A _ (by intro v s; norm_num [effectWeight])]
  congr 1
  funext v s i
  norm_num [weightedRows, effectWeight]

private theorem prod_historyEffect (q : ℝ) (H : Finset V) (h : H → Fin 2) (σ : V → Fin 2) :
    (∏ v : V, 2 * effectWeight q (history H h) v (σ v)) =
      (2 : ℝ) ^ H.card * likelihood H q h σ := by
  rw [← Finset.prod_subset (Finset.subset_univ H)]
  · rw [← Finset.prod_coe_sort]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, likelihood]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [effectWeight, history, v.property]
  · intro v hvU hvH
    norm_num [effectWeight, history, hvH]

theorem historyProbability_eq_contraction (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (hD : D ≠ 0) (H : Finset V) (h : H → Fin 2) :
    historyProbability A q H h =
      contraction A q (history H h) Finset.univ /
        ((2 : ℝ) ^ H.card * contraction A q (fun _ ↦ none) Finset.univ) := by
  let w := effectWeight q (history H h)
  let Z := (2 : ℝ) ^ Fintype.card V * (D : ℝ) ^ Fintype.card (Edge G)
  have hZW : graphSquaredNorm (weightedRows A w) = Z * contraction A q (history H h) Finset.univ := by
    rw [contraction_eq_partialContraction A hq hq₁, graphSquaredNorm_eq_partialContraction _ (by decide) hD]
    rfl
  have hZ : graphSquaredNorm A = Z * contraction A q (fun _ ↦ none) Finset.univ := by
    rw [contraction_empty_history, graphSquaredNorm_eq_partialContraction A (by decide) hD]
    rfl
  have hw := graphSquaredNorm_weightedRows A w (effectWeight_nonneg hq hq₁ (history H h))
  simp only [w, prod_historyEffect] at hw
  rw [hZW] at hw
  simp_rw [mul_assoc] at hw
  rw [← Finset.mul_sum] at hw
  have htwo : (2 : ℝ) ^ H.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hz : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast hD))
  have hm :
      (∑ σ : V → Fin 2, likelihood H q h σ * Complex.normSq (stateCoeff (siteRowsTensor A) σ)) =
        Z * contraction A q (history H h) Finset.univ / (2 : ℝ) ^ H.card :=
    (eq_div_iff_mul_eq htwo).mpr ((mul_comm _ _).trans hw.symm)
  unfold historyProbability
  rw [hm, hZ]
  have hswap : Z * contraction A q (history H h) Finset.univ / (2 : ℝ) ^ H.card =
      Z * (contraction A q (history H h) Finset.univ / (2 : ℝ) ^ H.card) := by ring
  rw [hswap, mul_div_mul_left _ _ hz, div_div]


theorem sum_flipWeight (q : ℝ) (s : Fin 2) : (∑ a : Fin 2, flipWeight q a s) = 1 := by
  fin_cases s <;> simp [Fin.sum_univ_two, flipWeight]

theorem sum_historyProbability (A : SiteRows G D 2) (q : ℝ) (H : Finset V)
    (hA : graphSquaredNorm A ≠ 0) : (∑ h : H → Fin 2, historyProbability A q H h) = 1 := by
  have hL (σ : V → Fin 2) : (∑ h : H → Fin 2, likelihood H q h σ) = 1 := by
    unfold likelihood
    rw [← Fintype.prod_sum (fun v : H ↦ fun a : Fin 2 ↦ flipWeight q a (σ v.1))]
    simp only [sum_flipWeight, Finset.prod_const_one]
  unfold historyProbability
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hL, one_mul]
  exact div_self hA

end PEPSProofs.ReadoutBorn

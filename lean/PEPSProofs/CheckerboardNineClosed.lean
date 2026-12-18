import PEPSProofs.CheckerboardDirectWeight
import PEPSProofs.CheckerboardNeighborhoodPlan
import PEPSProofs.ReadoutDeletionNearHalfSingletonCharge

/-! Inverse moments on a site with at least one closed leg. The target may be inactive. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open TNLean.PEPS (IncidentEdge)
open CheckerboardDirect (factor factor_moment)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

theorem negative_second {f n : ℕ} (hf : 2 < f) (hn : f ≤ n) :
    bornGammaMeanMoment n (-2) ≤ ENNReal.ofReal (readoutGammaSecond f) := by
  have he : (2 : ℝ) < n := by exact_mod_cast hf.trans_le hn
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    denseBath_bornGammaMeanMoment_neg_nat (hf.trans_le hn)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (readoutGammaSecond_decreasing (p' := n)
    (by exact_mod_cast hf) (by exact_mod_cast hn))
  norm_num [Finset.prod_range_succ, readoutGammaSecond]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
    show (n : ℝ) - 2 ≠ 0 by linarith]

omit [Fintype V] in
theorem closed_shape (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (v : V)
    {i j : ℕ} (hij : i ≤ j) :
    (if v ∈ H then 9 ^ i else 2 * 9 ^ i) ≤
      bornClosedSiteShape (D ^ j) (bornSiteProfile H y v) := by
  have h : 9 ^ i ≤ D ^ j := (Nat.pow_le_pow_left hD i).trans (Nat.pow_le_pow_right (by omega) hij)
  by_cases hv : v ∈ H
  · simpa [hv, bornClosedSiteShape, bornSiteProfile] using h
  simpa [hv, bornClosedSiteShape, bornSiteProfile] using Nat.mul_le_mul_left 2 h

theorem closed_moment (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B U : Finset V)
    (v : V) (hv : v ∉ U) (F : Finset (IncidentEdge G v)) (hc : BornCommonClosed v U F)
    {i : ℕ} (hi : i ≤ F.card) {q : ℝ} (hq : 0 ≤ q) (hq' : q < (9 : ℝ) ^ i)
    {a : ℝ≥0∞} (ha : 1 ≤ a) (hp : ∀ n : ℕ,
      (if v ∈ H then 9 ^ i else 2 * 9 ^ i) ≤ n → bornGammaMeanMoment n (-q) ≤ a) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 2 v,
      (∫⁻ z, factor H y B (insert v U) U q
        ((gaussianGraphSplit G D 2 v).symm (r, z)) ∂gaussianGraphSiteLaw G D 2 v) ≤ a := by
  have h := closed_shape hD H y v hi
  have hn : 9 ^ i ≤ bornClosedSiteShape (D ^ F.card) (bornSiteProfile H y v) := by
    refine le_trans ?_ h
    split <;> omega
  have hb := factor_moment (by omega : D ≠ 0) (by decide) H y B U v hv F hc q
    (Or.inl hq) (fun _ ↦ hq'.trans_le (by exact_mod_cast hn))
  filter_upwards [hb] with r hr
  refine hr.trans ?_
  split
  · exact hp _ h
  exact ha

/-- A site without a certified contact is never paid the one-leg price. -/
def contactCost (k : ℝ≥0∞) (_v : V) (_U : Finset V) (F : Finset (IncidentEdge G _v)) :=
  if 0 < F.card then k else ⊤

theorem contact_plan (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 9) {k o : ℝ≥0∞} (hk : 1 ≤ k) (ho : 1 ≤ o)
    (ht : ∀ n : ℕ, 18 ≤ n → bornGammaMeanMoment n (-q) ≤ k)
    (hm : ∀ n : ℕ, 9 ≤ n → bornGammaMeanMoment n (-q) ≤ k * o)
    {U T : Finset V} (P : BornTiltDeletionPlan G U T)
    (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (he : ∀ x z, (∀ v ∉ U \ T, x v = z v) → E x = E z) :
    (∫⁻ z, E z * factor H y B U T q z ∂gaussianGraphLaw G D 2) ≤
      P.cost (contactCost k) * o ^ ((U \ T) ∩ H).card * ∫⁻ z, E z ∂gaussianGraphLaw G D 2 := by
  rw [← CheckerboardPlan.cost_adjusted]
  refine bornTiltDeletionPlan_weighted_bound (by omega) (by decide) H H y y B q 0 _ ?_ P E hE he
  intro v A hv F hF
  by_cases h : 0 < F.card
  · simp only [CheckerboardPlan.adjusted, contactCost, ite_eq_left h]
    refine closed_moment hD H y B A v hv F hF (i := 1) h hq (by simpa using hq') ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le hk (by split <;> simp [ho])
    intro n hn
    by_cases hvH : v ∈ H
    · rw [ite_eq_left hvH]
      exact hm n (by simpa [hvH] using hn)
    rw [ite_eq_right hvH, mul_one]
    exact ht n (by simpa [hvH] using hn)
  have ho' : 0 < (if v ∈ H then o else (1 : ℝ≥0∞)) := by
    split
    · exact zero_lt_one.trans_le ho
    exact zero_lt_one
  simp only [CheckerboardPlan.adjusted, contactCost, ite_eq_right h, ENNReal.top_mul ho'.ne']
  exact Filter.Eventually.of_forall fun _ ↦ le_top

theorem contact_budget (R W : Finset V) (hRW : R ⊆ W)
    (h : ∀ v ∈ W \ R, 0 < supportDegree G R v) (k : ℝ≥0∞) :
    CheckerboardPlan.Budget (contactCost (G := G) k) R W (k ^ (W \ R).card) := by
  have ht : CheckerboardPlan.Budget (contactCost (G := G) k) (R ∪ (W \ R)) W 1 := by
    rw [Finset.union_sdiff_of_subset hRW]
    exact ⟨.stop _, le_rfl⟩
  have hb := CheckerboardPlan.Budget.block (a := 1) (C := k) Finset.sdiff_disjoint.symm h
    (fun _ _ _ _ _ _ hp ↦ by simp [contactCost, hp]) ht
  simpa using hb

theorem contacts (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 9) {k o : ℝ≥0∞} (hk : 1 ≤ k) (ho : 1 ≤ o)
    (ht : ∀ n : ℕ, 18 ≤ n → bornGammaMeanMoment n (-q) ≤ k)
    (hm : ∀ n : ℕ, 9 ≤ n → bornGammaMeanMoment n (-q) ≤ k * o)
    (R W : Finset V) (hRW : R ⊆ W) (h : ∀ v ∈ W \ R, 0 < supportDegree G R v)
    (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (he : ∀ x z, (∀ v ∉ W \ R, x v = z v) → E x = E z) :
    (∫⁻ z, E z * factor H y B (Finset.univ \ R) (Finset.univ \ W) q z ∂gaussianGraphLaw G D 2) ≤
      k ^ (W \ R).card * o ^ ((W \ R) ∩ H).card * ∫⁻ z, E z ∂gaussianGraphLaw G D 2 := by
  have heq : (Finset.univ \ R) \ (Finset.univ \ W) = W \ R := by
    ext u
    simp [and_comm]
  obtain ⟨P, hP⟩ := contact_budget R W hRW h k
  have hb := contact_plan hD H y B hq hq' hk ho ht hm P E hE (by rwa [heq])
  rw [heq] at hb
  exact hb.trans (mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl)

end PEPSProofs.ReadoutBorn.CheckerboardNine

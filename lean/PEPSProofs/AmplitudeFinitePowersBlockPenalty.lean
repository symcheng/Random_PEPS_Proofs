import PEPSProofs.AmplitudeFinitePowersProjection

/-! An eighth-moment bound rules out a block contraction below one half. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S A : Finset (TorusVertex L L)} {v : TorusVertex L L}
variable {T : Finset (Finset (TorusVertex L L))} {k : ℕ}

def penalty (T : Finset (Finset TV)) (k : ℕ) (x : gaussianGraphSamples TG D 1) :=
  ∑ U ∈ T.biUnion occupied, (2 * (2 : ℝ) ^ k * randomCoeff U x) ^ 8

def penaltyCost (k : ℕ) : ℝ := 2 ^ k * ((2 * 2 ^ k) ^ 8 * (8).factorial ^ k : ℝ)

omit [Fact (2 < L)] [NeZero D] in
theorem penalty_nonneg (T : Finset (Finset TV)) (k : ℕ) (x : gaussianGraphSamples TG D 1) :
    0 ≤ penalty T k x := by
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

omit [Fact (2 < L)] in
theorem half_of_penalty {x : gaussianGraphSamples TG D 1} (h : penalty T k x < 1)
    (ha : A ∈ T) (hc : A.card ≤ k) : 1 / 2 ≤ unitZ A x := by
  let c := 2 * (2 : ℝ) ^ k
  have hs (U : Finset TV) (hu : U ∈ occupied A) : -(c * randomCoeff U x) ≤ 1 := by
    by_contra! hn
    have hp := one_lt_pow₀ hn (by decide : 8 ≠ 0)
    rw [Even.neg_pow (by decide : Even 8)] at hp
    exact h.not_ge (hp.le.trans (Finset.single_le_sum
      (f := fun W ↦ (c * randomCoeff W x) ^ 8) (fun _ _ ↦ by positivity)
      (Finset.mem_biUnion.mpr ⟨A, ha, hu⟩)))
  have ht := Finset.sum_le_sum hs
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← unit_centered, Finset.sum_const,
    nsmul_eq_mul, mul_one] at ht
  have hb : ((occupied A).card : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Finset.card_erase_le).trans
      ((Finset.card_powerset A).le.trans (Nat.pow_le_pow_right (by decide) hc))
  apply le_of_mul_le_mul_left _ (by unfold c; positivity : 0 < c)
  unfold c at *
  linarith only [ht, hb]

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem occupied_card (hc : ∀ A ∈ T, A.card ≤ k) :
    (T.biUnion occupied).card ≤ T.card * 2 ^ k := by
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun A ha ↦ Finset.card_erase_le.trans
    ((Finset.card_powerset A).le.trans (Nat.pow_le_pow_right (by decide) (hc _ ha)))

theorem penalty_mean (hv : v ∉ S) (hu : T.biUnion id ⊆ S) (hc : ∀ A ∈ T, A.card ≤ k) :
    Integrable (penalty T k) (law L D) ∧
      (∫ x, penalty T k x ∂law L D) ≤ T.card * penaltyCost k * (D : ℝ)⁻¹ ^ 8 := by
  let c := 2 * (2 : ℝ) ^ k
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  have hi (U : Finset TV) : Integrable (fun x ↦ (c * randomCoeff U x) ^ 8) (law L D) := by
    simp only [mul_pow]
    exact (randomCoeff_integrable_pow _ _).const_mul _
  refine ⟨integrable_finsetSum _ (fun U _ ↦ hi U), ?_⟩
  unfold penalty
  rw [integral_finsetSum _ (fun U _ ↦ hi U)]
  let b : ℝ := c ^ 8 * ((8 : ℕ).factorial : ℝ) ^ k * (D : ℝ)⁻¹ ^ 8
  refine le_trans (b := ∑ _ ∈ T.biUnion occupied, b) (Finset.sum_le_sum ?_) ?_
  · intro U hU
    obtain ⟨A, ha, hm⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hm
    have hsub := Finset.mem_powerset.mp hs
    have hab : A ⊆ S := fun _ h ↦ hu (Finset.mem_biUnion.mpr ⟨A, ha, h⟩)
    have hp := halfPerimeter_pos hv U (hsub.trans hab) (Finset.nonempty_iff_ne_empty.mpr hne)
    have hd := pow_le_pow_of_le_one (by positivity : 0 ≤ (D : ℝ)⁻¹) hq (show 1 ≤ halfPerimeter U from hp)
    rw [pow_one] at hd
    have he := torus_even_moment (D := D) U 8 (by decide)
    simp only [Even.pow_abs (by decide : Even 8)] at he
    simp_rw [mul_pow c, integral_const_mul]
    unfold b
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsub).trans (hc _ ha)))
      (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h : ((T.biUnion occupied).card : ℝ) ≤ (T.card : ℝ) * 2 ^ k := by
      exact_mod_cast occupied_card hc
    refine (mul_le_mul_of_nonneg_right h (by unfold b c; positivity : 0 ≤ b)).trans_eq ?_
    unfold penaltyCost b c
    ring

end PEPSProofs.AmplitudeFinitePowers

import PEPSProofs.CheckerboardWardHigher
import PEPSProofs.CheckerboardWardWhiteMoments

/-! Three independent white-site Haar rotations for D = 6 and p ≥ 3.
Keep the signal on the selected subset of the three input legs. -/

open Matrix Finset ManyBody PermutationRepresentation TensorPower MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn
namespace HigherWard

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L) {p : ℕ}

def fourProbe (p : ℕ) :=
  cbWardLegOperator (Fin 6) (Fin p) cbWardAll4 -
    (1 / 6 : ℂ) • cbWardLegOperator (Fin 6) (Fin p) cbWardDensity4

/-- Tracelessness kills all terms except the swap on each selected leg.
The identity on the complement retains the appropriate partial trace. -/
theorem pair_test (hp : 3 ≤ p) (M : Op L p) (hM : M.IsHermitian)
    (hz : ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0) :
    cbWardTest J (fun _ ↦ M) (unitaryTwirl (pairProbe p)) 1 =
      ((signal p ^ J.card * ‖regionMatrix M J‖ ^ 2 : ℝ) : ℂ) := by
  have hI : (1 : Matrix (Fin 2 → White p) (Fin 2 → White p) ℂ) =
      ∑ _ : Unit, (1 : ℂ) • permOp (copyPerm (White p) 2) 1 := by
    ext
    simp [Matrix.one_apply]
  rw [pairProbe, pair_twirl hp, hI, cbWard_test_sum J (fun _ : Unit ↦ 1)]
  simp only [cbWardExpansion, Fintype.sum_unique, prod_const_one, one_mul]
  rw [sum_eq_single (fun _ ↦ cbWardPair)]
  · have he : cbWardSignalPerms J (fun _ ↦ cbWardPair) = cbWardSwapAt J := by
      funext l
      by_cases hl : l ∈ J <;> simp [cbWardSignalPerms, cbWardLocalPerms, cbWardSwapAt, hl]
    have hne : cbWardPair ≠ 1 := by decide
    change _ * cbWardContraction (cbWardSignalPerms J _) _ = _
    rw [he, cbWard_swap_norm J M hM, prod_const, card_univ, Fintype.card_coe]
    simp [pairCoeff, hne]
  · intro s _ hs
    exact mul_eq_zero_of_right _ (cbWard_pair_killed J M hz s hs)
  · simp

private theorem density_twirl (hp : 3 ≤ p) :
    unitaryTwirl (densityProbe p) =
      ∑ σ, pairCoeff p 0 σ • permOp (copyPerm (White p) 2) σ := by
  simpa only [densityProbe, White, zero_smul, sub_zero] using pair_twirl hp 0

omit [DecidableEq L] in
private theorem factor_bound (hp : 3 ≤ p) (hL : Fintype.card L = 3) :
    (∑ σ, ‖pairCoeff p 0 σ‖) ^ (Fintype.card L - J.card) *
      (∑ σ, cbWardKeepWeight 2 3 (fourCoeff p) σ) ^ J.card ≤
        1 / 8 * signal p ^ J.card := by
  have hc : (∑ σ, cbWardKeepWeight 2 3 (fourCoeff p) σ) ≤ 1 / 2 * signal p := by
    simpa [cbWardKeepWeight, cbWardKeep4] using (div_le_iff₀ (signal_pos hp)).mp (four_price hp)
  have hq := (pair_price hp).1
  have hj := (card_le_univ J).trans_eq hL
  have hz := signal_pos hp
  have hn : 0 ≤ ∑ σ, cbWardKeepWeight 2 3 (fourCoeff p) σ :=
    sum_nonneg fun _ _ ↦ cbWard_keep_nonneg _ _ _ _
  rw [hL]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (3 - J.card) * (1 / 2 * signal p) ^ J.card := by gcongr
    _ = _ := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      norm_num

/-- All fixed-signal terms vanish. The contraction bound applies to
the remaining permutations, including the density marginals. -/
theorem four_test_le (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (X : Fin 4 → Op L p) (hx : CbWardSignalInput J 2 3 X) (hh : (X 2).IsHermitian) :
    ‖cbWardTest J X (unitaryTwirl (fourProbe p)) (cbWardExtend (unitaryTwirl (densityProbe p)))‖ ≤
      1 / 8 * (cbWardTest J (fun _ ↦ X 2) (unitaryTwirl (pairProbe p)) 1).re := by
  let _ : NeZero p := ⟨by omega⟩
  rw [pair_test J hp _ hh hx.traceless, Complex.ofReal_re, fourProbe, four_twirl hp,
    density_twirl hp, cbWard_extend_sum, cbWard_test_sum]
  refine (cbWard_expansion_bound J cbWardDensityOnly 2 3 X hx
    (fun σ ↦ ⟨cbWard_density_only σ _ (by decide), cbWard_density_only σ _ (by decide)⟩)
    (fourCoeff p) (pairCoeff p 0)).trans ?_
  rw [← mul_assoc (1 / 8 : ℝ)]
  exact mul_le_mul_of_nonneg_right (factor_bound J hp hL) (sq_nonneg _)

theorem fourProbe_eq (p : ℕ) : fourProbe p = cbWardJoin (densityProbe p) (pairProbe p) := by
  rw [fourProbe, densityProbe, cbWard_leg_join cbWardAll4 cbWardPair cbWardPair (by decide) (by decide),
    cbWard_leg_join cbWardDensity4 cbWardPair (1 : Equiv.Perm (Fin 2)) (by decide) (by decide), pairProbe]
  ext
  simp only [cbWard_join_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable (S M : Op L p)

def densityTest (T : Op L p) := cbWardEval (cbWardDouble T) (fun _ ↦ densityProbe p)

private theorem first_input (hs : S.PosSemidef) (ht : S.trace = 1)
    (hz : ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0) :
    CbWardSignalInput J 2 3 (Fin.append (cbWardDouble S) (cbWardDouble M)) := by
  refine ⟨by decide, rfl, ?_, hz⟩
  intro v ha hb
  fin_cases v
  · exact ⟨hs, ht⟩
  · exact ⟨hs, ht⟩
  · exact (ha rfl).elim
  · exact (hb rfl).elim

/-- Joint four-copy moment against a two-copy normalization, on the
same three independently rotated inputs. This includes a zero denominator
without forming a quotient of integrals. -/
theorem haar_first_moment (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (ht : S.trace = 1) (hm : M.IsHermitian)
    (hz : ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0) :
    let μ := cbWardHaar L (White p)
    let H := fun U : Rotations L p ↦ densityTest (cbWardSpin U S)
    let X := fun U : Rotations L p ↦ cbWardRawX J (cbWardSpin U M)
    Integrable X μ ∧ Integrable (fun U ↦ H U * X U) μ ∧
      ‖∫ U, H U * X U ∂μ‖ ≤ 1 / 8 * (∫ U, X U ∂μ).re := by
  intro μ H X
  have h := four_test_le J hp hL _ (first_input J S M hs ht hz) hm
  rw [fourProbe_eq] at h
  have he := cbWard_average_test J (cbWardDouble M) (pairProbe p) 1
  rw [cbWard_twirl_one] at he
  obtain ⟨hi, hj⟩ := cbWard_average_join J (cbWardDouble S) (cbWardDouble M) (densityProbe p) (pairProbe p)
  refine ⟨cbWard_integrable_test J (cbWardDouble M) (pairProbe p) 1, hi, ?_⟩
  change (∫ U, X U ∂μ) = _ at he
  change (∫ U, H U * X U ∂μ) = _ at hj
  rw [hj, he]
  exact h

end HigherWard

end PEPSProofs.ReadoutBorn

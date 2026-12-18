import PEPSProofs.ReadoutDeletionWideStep
import PEPSProofs.ReadoutDeletionTrivialStep

/-! Extend the contour-tail estimate to every torus via the exact
binary-channel bound and the disappearance of exterior supports. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- A rate valid for all large tori gives the same rate for all torus
sizes after changing the prefactor. -/
theorem torusStepError_uniform_of_large {D : ℕ} (hD : D ≠ 0) {q ρ C₀ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1 / 2) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hC₀ : 0 < C₀) (L₀ : ℕ)
    (hLarge : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], max 4 L₀ ≤ L →
      ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C₀ * (1 - 2 * q) * ρ ^ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  let M := max 4 L₀
  let B := (ρ ^ (M * M))⁻¹
  have hB : 0 < B := inv_pos.mpr (pow_pos hρ _)
  refine ⟨C₀ + B, by positivity, ?_⟩
  intro L _ _ H v R hv
  have hFact : 0 ≤ 1 - 2 * q := by linarith
  have hRate : 0 ≤ ρ ^ R := pow_nonneg hρ.le _
  by_cases hL : M ≤ L
  · have h4 : 4 ≤ L := (le_max_left 4 L₀).trans hL
    let _ : Fact (2 < L) := ⟨by omega⟩
    exact (hLarge L hL H v R hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hFact) hRate)
  · by_cases hR : Fintype.card (TorusVertex L L) ≤ R
    · rw [torusStepError_eq_zero_of_card_le_radius D hq (by linarith) hD H v R hR]
      positivity
    · have hCard : Fintype.card (TorusVertex L L) = L * L := by
        simp [TorusVertex, Fintype.card_prod, ZMod.card]
      have hN : R ≤ M * M := (le_of_lt (not_le.mp hR)).trans (hCard ▸ Nat.mul_le_mul (le_of_not_ge hL) (le_of_not_ge hL))
      have hPow := pow_le_pow_of_le_one hρ.le hρ₁ hN
      have hUnit : 1 ≤ B * ρ ^ R := by
        calc
          _ = B * ρ ^ (M * M) := (inv_mul_cancel₀ (pow_pos hρ _).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow hB.le
      calc
        _ ≤ 1 - 2 * q := torusStepError_le_flip D hq hq₁.le hD H v R hv
        _ ≤ (1 - 2 * q) * (B * ρ ^ R) := (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hUnit hFact)
        _ = B * (1 - 2 * q) * ρ ^ R := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hFact) hRate

/-- The four-copy activity bound on tori that admit the initial path. -/
def TorusWideSharpMomentBound (d : ℕ) (q : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
      ∀ (h : H → Fin 2) (a : Fin 2) (S : Finset (TorusVertex L L)),
        letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
        let Q := torusGraph L L
        let B := torusPrefixBall v R
        v ∈ S → (Q.induce (S : Set (TorusVertex L L))).Connected → ¬ S ⊆ B →
          (∫⁻ x, deletionSharpActivity q (history H h) B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw Q (d + 1) 2) ≤
            ENNReal.ofReal (wideSharpSpinWeight ((d + 1 : ℕ) : ℝ) q L S.card (supportBoundaryCount Q S) ^ 2)

/-- The uniform large-bond per-step rate follows from the centered
Gaussian second moment on one support. -/
theorem largeBond_torusStepError_uniform_of_wideSharpMoment
    (d : ℕ) (hd : 64 ≤ d + 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (hDecay : 48 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * decayParameter q)
    (hMoment : TorusWideSharpMomentBound d q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError (d + 1) q H v R ≤ C * (1 - 2 * q) * Real.exp (-decayParameter q / 8) ^ R := by
  obtain ⟨L₀, C₀, hC₀, hLarge⟩ := largeBond_torusStepError_of_wideSharpMoment d hd hq hq₁ hDecay
  have hDecayPos : 0 < decayParameter q := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (((d + 1 : ℕ) : ℝ))) hn]
  refine torusStepError_uniform_of_large (Nat.succ_ne_zero d) hq hq₁ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith)) hC₀ L₀ ?_
  intro L _ _ _ hL H v R hv
  exact hLarge L hL H v R hv (hMoment L ((le_max_left _ _).trans hL) H v R hv)

end PEPSProofs.ReadoutBorn

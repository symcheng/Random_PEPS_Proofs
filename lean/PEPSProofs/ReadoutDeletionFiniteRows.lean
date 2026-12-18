import PEPSProofs.ReadoutDeletionFiniteStep
import PEPSProofs.ReadoutWickTorusMoment

/-! The finite-D readout rows obtained from the exact four-copy moment
and the audited contour-tail certificates. -/

open TNLean.PEPS (TorusVertex)

namespace PEPSProofs.ReadoutBorn

/-- The actual Gaussian four-copy estimate supplies the moment premise
for each finite-D row. -/
theorem torusWideSharpMomentBound_gaussian (d : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    TorusWideSharpMomentBound d q := by
  intro L _ _ _ _ H v R _ hist a S
  dsimp only
  intro hv hS _
  exact lintegral_torus_deletionSharpActivity_sq_le (Nat.succ_pos d) hq hq₁ (history H hist)
    (torusPrefixBall v R) S v hv hS a

/-- True-history locality for the finite-D row (D ≥ 16), (q ≥ 1/16). -/
theorem sixteen_torusStepError_uniform (D : ℕ) (hD : 16 ≤ D) {q ρ : ℝ} (hq : 1 / 16 ≤ q) (hq₁ : q ≤ 1 / 2)
    (hρ₀ : 99858 / 100000 < ρ) (hρ₁ : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  by_cases hh : q = 1 / 2
  · subst q
    refine ⟨1, zero_lt_one, ?_⟩
    intro L _ _ H v R _
    rw [torusStepError_half]
    norm_num
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  exact sixteen_torusStepError_uniform_of_sharpMoment d hD hq (lt_of_le_of_ne hq₁ hh) hρ₀ hρ₁
    (torusWideSharpMomentBound_gaussian d (by linarith) (by linarith))

end PEPSProofs.ReadoutBorn

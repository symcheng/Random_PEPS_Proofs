import PEPSProofs.ReadoutDeletionNearHalfRate
import PEPSProofs.ReadoutDeletionWideUniform

/-! Assemble the near-fair-coin row from the traced support envelope
and the same-draw fourth-moment cavity argument. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The remaining fully traced conditional costs and finite shape
estimate for the direct Born proof. The noised activity contributes
the fourth-root factor `(2 - 2*q)^(2*n)`. -/
structure ReadoutNearHalfTracedEnvelope (D : ℕ) (q : ℝ) where
  seam : ℝ
  seam_one_le : 1 ≤ seam
  prefactor : ℝ
  prefactor_pos : 0 < prefactor
  weight : ∀ (L : ℕ) [NeZero L], TorusVertex L L → Finset (TorusVertex L L) → ℝ
  nonnegative : ∀ (L : ℕ) [NeZero L] (v : TorusVertex L L) (S : Finset (TorusVertex L L)), 0 ≤ weight L v S
  size_bound : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (v : TorusVertex L L) (n : ℕ),
      ∑ S : RootedTorusSupport v n, weight L v S.val ≤
        prefactor * (contourPrefactor n * ((990025 / 1000000) * seam ^ ((L : ℝ)⁻¹)) ^ n)
  activity_and_cost : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (h : TorusVertex L L → Option (Fin 2)) (B : Finset (TorusVertex L L))
      (v : TorusVertex L L) (a : Fin 2) (n : ℕ) (S : RootedTorusSupport v n),
      h v = none → v ∈ B → ¬ S.val ⊆ B →
    ∃ (C : Finset (TorusVertex L L))
      (cost : ReadoutNearHalfCosts (G := torusGraph L L) (D := D) q h B S.val C) (A : ℝ≥0∞),
      S.val ⊆ C ∧ C ⊆ closedSupportNeighborhood (torusGraph L L) S.val ∧
      (∫⁻ x, deletionSharpActivity q h B S.val v a x ^ (4 : ℕ) ∂gaussianGraphLaw (torusGraph L L) D 2) ≤ A ∧
      A ^ (1 / 4 : ℝ) * cost.combined ≤ ENNReal.ofReal (((2 - 2 * q) ^ 2) ^ n * weight L v S.val)

set_option maxHeartbeats 1400000 in
/-- The D≥6 row follows from the traced envelope in the original proof,
with its original noise threshold and size rate. -/
theorem nearHalf_torusStepError_uniform_of_tracedEnvelope (D : ℕ) (hD : 6 ≤ D) {q ρ : ℝ}
    (hq : 499 / 1000 ≤ q) (hq₁ : q < 1 / 2) (hρ₀ : 99998 / 100000 < ρ) (hρ₁ : ρ < 1)
    (cert : ReadoutNearHalfTracedEnvelope D q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  have hq₀ : 0 < q := by linarith
  have hD' : D ≠ 0 := by omega
  have hr : 0 < nearHalfReadoutInflation q := nearHalfReadoutInflation_pos hq₀ hq₁.le
  have hBase : 0 < nearHalfReadoutBase q := by
    unfold nearHalfReadoutBase
    positivity
  obtain ⟨L₀, C, hC, hTail⟩ := contourSupportTail hBase
    ((nearHalfReadoutBase_lt hq hq₁.le).trans hρ₀) hρ₁ cert.seam_one_le
  let r₂ := ((2 * q) ^ (2 : ℕ))⁻¹
  have hr₂ : 0 < r₂ := by unfold r₂; positivity
  let C₀ := r₂ * cert.prefactor * C
  have hC₀ : 0 < C₀ := mul_pos (mul_pos hr₂ cert.prefactor_pos) hC
  refine torusStepError_uniform_of_large hD' hq₀ hq₁ (hBase.trans ((nearHalfReadoutBase_lt hq hq₁.le).trans hρ₀))
    hρ₁.le hC₀ L₀ ?_
  intro L _ _ _ hL H v R hv
  let Q := torusGraph L L
  let B := torusPrefixBall v R
  have hvB : v ∈ B := by simp [B, torusPrefixBall]
  let U := exteriorRootComponents Q B v
  let f (S : Finset (TorusVertex L L)) := r₂ * nearHalfReadoutInflation q ^ S.card * cert.weight L v S
  have hf (S : Finset (TorusVertex L L)) : 0 ≤ f S :=
    mul_nonneg (mul_nonneg hr₂.le (pow_nonneg hr.le _)) (cert.nonnegative L v S)
  have h4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hStep := readoutStep_integral_le_support_sum (G := Q) hq₀ hq₁ hD' H B v hv
    hvB f (fun S _ ↦ hf S) (by
      intro h a S hS
      have hp := (mem_exteriorRootComponents Q B v S).mp hS
      let S' : RootedTorusSupport v S.card := ⟨S, hp.1, rfl, connected_of_mem_exteriorRootComponents Q hS⟩
      have hv' : history H h v = none := by simp [history, hv]
      obtain ⟨C, cost, A, hSC, hCW, hA, hCost⟩ :=
        cert.activity_and_cost L h4 (history H h) B v a S.card S' hv' hvB hp.2.2
      exact torus_nearHalf_sharpExteriorContribution_bound hq₀ hq₁ hD' (history H h) B C v S' a hv' hSC hCW
        cost A hA (cert.weight L v S) hCost)
  have hSmall := readoutExterior_sum_le_rooted_torus_sum v R f hf
  let sizes := Finset.Icc (R + 2) (Fintype.card (TorusVertex L L))
  have hSum :
      (∑ n ∈ sizes, ∑ S : RootedTorusSupport v n, f S.val) ≤ C₀ * ρ ^ R := by
    calc
      _ ≤ ∑ n ∈ sizes, (r₂ * cert.prefactor) *
          (contourPrefactor n * (nearHalfReadoutBase q * cert.seam ^ ((L : ℝ)⁻¹)) ^ n) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hCard (S : RootedTorusSupport v n) : S.val.card = n := S.property.2.1
        simp only [f, hCard, ← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (cert.size_bound L h4 v n) (mul_nonneg hr₂.le (pow_nonneg hr.le _))).trans_eq ?_
        simp only [nearHalfReadoutBase, mul_pow]
        ring
      _ = (r₂ * cert.prefactor) * ∑ n ∈ sizes,
          (contourPrefactor n * (nearHalfReadoutBase q * cert.seam ^ ((L : ℝ)⁻¹)) ^ n) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        have hh := hTail L R sizes ((le_max_right _ _).trans hL)
          (fun n hn ↦ (show R ≤ R + 2 by omega).trans (Finset.mem_Icc.mp hn).1)
        exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hr₂.le cert.prefactor_pos.le)).trans_eq (mul_assoc _ _ _).symm
  change torusStepError D q H v R ≤ _
  calc
    _ ≤ (1 - 2 * q) / 2 * ∑ S ∈ U, f S := hStep
    _ ≤ (1 - 2 * q) / 2 * (C₀ * ρ ^ R) := mul_le_mul_of_nonneg_left (hSmall.trans hSum) (by linarith)
    _ ≤ _ := by
      have hq' : (1 - 2 * q) / 2 ≤ 1 - 2 * q := by linarith
      convert mul_le_mul_of_nonneg_right hq' (mul_nonneg hC₀.le (pow_nonneg (by linarith : 0 ≤ ρ) _)) using 1
      ring

end PEPSProofs.ReadoutBorn

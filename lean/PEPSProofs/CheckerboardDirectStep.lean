import PEPSProofs.CheckerboardDirectReport
import PEPSProofs.CheckerboardDirectTail
import PEPSProofs.CheckerboardAdaptiveSampling

/-! From the direct moments to a uniform one-step bound under the true Born law. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)
variable {D L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem measurable_summand (hD : D ≠ 0) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (B S : Finset TV) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    AEMeasurable (fun z ↦
      ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows z) 0 (history H y) B S v 0) ^ s *
        ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) ^ (1 - s))
      (gaussianGraphLaw Γ D 2) := by
  have hm : Measurable (term (G := Γ) (D := D) H y B S v 0 s) :=
    (bornSupportExteriorDensity_measurable H y S).mul
      (((deletionSharpActivity_measurable _ _ _ _ _ _).pow_const _).mul
        (weight_measurable _ _ _ _ _ _ _))
  exact hm.aemeasurable.congr (term_eq hD H y B S v 0 hs.le hs₁)

theorem history_mean (hD : D ≠ 0) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (hv : v ∉ H) (r : ℕ) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v,
      moment D H y v r 0 s S ≤ ENNReal.ofReal M) :
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v (torusPrefixBall v r)
      ∂gaussianGraphLaw Γ D 2) ≤ M / (2 : ℝ) ^ H.card := by
  let B := torusPrefixBall v r
  have hi := (checkerboardFrozenHistoryError_integrable (G := Γ) hD H y v hv B).const_mul
    ((2 : ℝ) ^ H.card)
  rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z ↦
    mul_nonneg (by positivity) (mul_nonneg (bornHistoryMass_nonneg _ _ _ _)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))))]
  refine le_trans ?_ hb
  unfold moment
  rw [← lintegral_finsetSum' _ (fun S _ ↦ measurable_summand hD H y v B S hs hs₁)]
  refine lintegral_mono_ae ?_
  filter_upwards [sharp_pos (G := Γ) hD] with z hz
  exact frozen_fractional _ hD H y v hv B (by simp [B, torusPrefixBall]) hz hs hs₁

theorem step_one (hD : D ≠ 0) (color : Set TV) (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    CheckerboardBallStepBound L D 2 color r M := by
  intro H v _ _ hv
  have hi := integrable_finsetSum Finset.univ (fun y _ ↦ checkerboardFrozenHistoryError_integrable
    (G := Γ) (p := 2) hD H y v hv (checkerboardBallMask v r))
  refine le_trans (integral_mono_ae hi (integrable_const (1 : ℝ)) ?_) ?_
  · filter_upwards [sharp_pos (G := Γ) hD,
      gaussianGraph_partialContraction_ae_pos (G := Γ) hD (by decide : 1 < 2)] with z hz hu
    rw [← sum_bornHistoryMass (gaussianGraphRows z) (by decide : 2 ≠ 0) H Finset.univ
      (hu _).ne']
    exact Finset.sum_le_sum fun y _ ↦ (frozen_le _ H y v hv _ hz).1
  simpa only [integral_const, probReal_univ, one_smul] using hM

theorem step_of_moments (hD : D ≠ 0) (color : Set TV)
    (hc : ∀ u ∈ color, ∀ w ∈ color, ¬(Γ).Adj u w)
    (r : ℕ) (hr : checkerboardUseBall L r) {s M : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hM : 0 ≤ M)
    (hb : ∀ (H : Finset TV) (y : H → Fin 2) (v : TV),
      v ∉ H → (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(Γ).Adj x z) →
      ∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v,
        moment D H y v r 0 s S ≤ ENNReal.ofReal M) :
    CheckerboardBallStepBound L D 2 color r M := by
  intro H v hH hv hf
  have hsub : ∀ u ∈ insert v H, u ∈ color := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact hv
    exact hH h
  have hK : ∀ u ∈ insert v H, ∀ w ∈ insert v H, ¬(Γ).Adj u w :=
    fun u hu w hw ↦ hc u (hsub u hu) w (hsub w hw)
  rw [checkerboardBallMask, ite_eq_left hr, integral_finsetSum _ (fun y _ ↦
    checkerboardFrozenHistoryError_integrable (G := Γ) hD H y v hf (torusPrefixBall v r))]
  refine le_trans (Finset.sum_le_sum (fun y _ ↦
    history_mean hD H y v hf r hs hs₁ hM (hb H y v hf hK))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem uniform_step (hD : D ≠ 0)
    (tail :
    ∃ (s ρ C : ℝ) (N : ℕ), 0 < s ∧ s < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)], N ≤ n →
      ∀ (H : Finset (TorusVertex n n)) (y : H → Fin 2) (v : TorusVertex n n),
        v ∉ H → (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(torusGraph n n).Adj x z) →
        ∀ (R : ℕ) (a : Fin 2),
          ∑ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v R) v,
            moment D H y v R a s S ≤ ENNReal.ofReal (C * ρ ^ R)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (color : Set (TorusVertex n n)),
        (∀ u ∈ color, ∀ w ∈ color, ¬(torusGraph n n).Adj u w) →
        ∀ r, checkerboardUseBall n r →
          CheckerboardBallStepBound n D 2 color r (C * Real.exp (-β) ^ r) := by
  obtain ⟨s, ρ, C, N, hs, hs₁, hρ, hρ₁, hC, hb⟩ := tail
  refine ⟨C + (ρ ^ N)⁻¹, -Real.log ρ, by positivity, neg_pos.mpr (Real.log_neg hρ hρ₁), ?_⟩
  intro n _ _ _ color hc r hr
  rw [neg_neg, Real.exp_log hρ, add_mul]
  by_cases hn : N ≤ n
  · refine step_of_moments hD color hc r hr hs hs₁.le (by positivity) ?_
    intro H y v hf hK
    exact (hb n hn H y v hf hK r 0).trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (by positivity)))
  apply step_one hD
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  exact pow_le_pow_of_le_one hρ.le hρ₁.le (by have := hr.2; omega)

end PEPSProofs.ReadoutBorn.CheckerboardDirect

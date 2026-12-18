import PEPSProofs.BornTiltLocalization
import PEPSProofs.CheckerboardBallTail

/-! From log cross-ratios to one-step errors. Each history is weighted under
its own Born tilt. We use the same Gaussian sample for both masks. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected torusGraph_adj_right)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn
open SequentialSampling (normalizedMass finiteTV)
open BiasConstant (insertion crossRatio)

variable {L D p r : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H U S : Finset (TorusVertex L L)} {v : TorusVertex L L} {C β : ℝ}

omit [Fact (2 < L)] in
theorem checkerboardFrozenWeight_profile (h : H → Fin p) (hv : v ∉ H) (b : Fin p) :
    ∃ a : ↥(insert v H : Finset TV) → Fin p, ∀ (A : SquareTorusRows L D p) U,
      checkerboardFrozenWeight A H h v U b =
        partialContraction (bornDefectRows A (insert v H) a) U := by
  let a (w : (insert v H : Finset TV)) := if hw : w.val ∈ H then h ⟨w.val, hw⟩ else b
  refine ⟨a, fun A U ↦ ?_⟩
  unfold checkerboardFrozenWeight
  congr 1
  funext w s
  by_cases hwv : w = v
  · subst w
    simp [bornDefectRows, a, hv]
  by_cases hw : w ∈ H <;> simp [bornDefectRows, a, hwv, hw]

variable [NeZero p]

omit [Fact (2 < L)] in
theorem checkerboardFrozenWeight_ae_pos (hD : D ≠ 0) (h : H → Fin p) (hv : v ∉ H) :
    ∀ᵐ z ∂gaussianGraphLaw (TG) D p, ∀ b U,
      0 < checkerboardFrozenWeight (gaussianGraphRows z) H h v U b := by
  apply ae_all_iff.mpr
  intro b
  obtain ⟨a, ha⟩ := checkerboardFrozenWeight_profile (D := D) h hv b
  simpa only [ha] using gaussianGraph_bornDefect_ae_pos (G := TG) hD (NeZero.ne p) (insert v H) a

def frozenInsertion (A : SquareTorusRows L D p) (H : Finset TV) (h : H → Fin p)
    (v : TV) (M : Finset TV) (b : Fin p) :=
  insertion (fun U ↦ checkerboardFrozenWeight A H h v U b) v (M.erase v)

theorem checkerboard_log_error (hD : D ≠ 0) (h : H → Fin p) (hv : v ∉ H)
    (hK : ∀ u ∈ insert v H, ∀ w ∈ insert v H, ¬(TG).Adj u w)
    (hC : 0 < C) (hβ : 0 < β) (decay : CheckerboardDecay D p C β) (r : ℕ) (b : Fin p) :
    let W := fun z ↦ frozenInsertion (gaussianGraphRows (G := TG) (D := D) z) H h v
    let ν := gaussianGraphBornTilt (G := TG) (D := D) H h
    let E := fun z ↦ |Real.log (W z (checkerboardBallMask v r) b) -
      Real.log (W z Finset.univ b)|
    Integrable E ν ∧ (∫ z, E z ∂ν) ≤ C * ballShellCost β * Real.exp (-(β / 2)) ^ r := by
  intro W ν E
  have hac : ν ≪ gaussianGraphLaw (TG) D p := withDensity_absolutelyContinuous _ _
  have hpos := hac.ae_le (checkerboardFrozenWeight_ae_pos hD h hv)
  let F (z : gaussianGraphSamples (TG) D p) (U : Finset TV) :=
    checkerboardFrozenWeight (gaussianGraphRows z) H h v U b
  apply ball_log_cost (ν := ν) (F := F) v r (by filter_upwards [hpos] with z hz using hz b) hC hβ
  intro U w hvw hU hw
  obtain ⟨a, ha⟩ := checkerboardFrozenWeight_profile (D := D) h hv b
  obtain ⟨hi, hb⟩ := decay L H (insert v H) h a hK U v w hvw hU hw
  simp only [crossRatio, F, ha]
  refine ⟨?_, hb⟩
  have hm := (measurable_bornDefectCrossRatio (G := TG) (D := D) (insert v H) a U v w).log
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using hi)

omit [NeZero p] [Fact (2 < L)] in
theorem checkerboardFrozenWeight_erase (A : SquareTorusRows L D p) (h : H → Fin p)
    (v : TV) (U : Finset TV) (b : Fin p) :
    checkerboardFrozenWeight A H h v (U.erase v) b =
      partialContraction (bornDefectRows A H h) (U.erase v) := by
  apply partialContraction_eq_of_rows_on
  intro x hx
  funext i
  simp [bornDefectRows, (Finset.mem_erase.mp hx).1]

omit [NeZero p] [Fact (2 < L)] in
theorem normalizedMass_frozenInsertion (A : SquareTorusRows L D p) (h : H → Fin p)
    (hpos : ∀ b U, 0 < checkerboardFrozenWeight A H h v U b) (hU : v ∈ U) :
    normalizedMass (frozenInsertion A H h v U) =
      normalizedMass (checkerboardFrozenWeight A H h v U) := by
  let d := partialContraction (bornDefectRows A H h) (U.erase v)
  have he (b : Fin p) : checkerboardFrozenWeight A H h v (U.erase v) b = d :=
    checkerboardFrozenWeight_erase A h v U b
  funext b
  have hd : 0 < d := (he b) ▸ hpos b (U.erase v)
  simp only [normalizedMass, frozenInsertion, insertion, Finset.insert_erase hU, he]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hd.ne']

/-- Reindex the ordered-history change of measure by a finite set. -/
theorem bornHistoryMass_integral_mul {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ} (H : Finset V) (h : H → Fin p)
    (f : gaussianGraphSamples G D p → ℝ) (hf : Integrable f (gaussianGraphBornTilt H h)) :
    let μ := gaussianGraphLaw G D p
    let ν := gaussianGraphBornTilt H h
    let M := fun z ↦ bornHistoryMass (gaussianGraphRows z) H Finset.univ h * f z
    Integrable M μ ∧ (∫ z, M z ∂μ) = (∫ z, f z ∂ν) / (p : ℝ) ^ H.card := by
  obtain ⟨n, e, rfl⟩ : ∃ (n : ℕ) (e : Fin n ↪ V), H = reportedSites e :=
    ⟨H.card, (H.orderEmbOfFin rfl).toEmbedding, (H.map_orderEmbOfFin_univ rfl).symm⟩
  have he : sharpOrderedLabels e (h ∘ reportedSitesEquiv e) = h := by
    funext a
    simp [sharpOrderedLabels]
  have ha := sharpOrderedHistoryMass_integral_mul e (h ∘ reportedSitesEquiv e) f
    (by rw [he]; exact hf)
  simpa only [sharpOrderedHistoryMass, he, reportedSites_card] using ha

theorem checkerboard_expected_error (hD : D ≠ 0) (h : H → Fin p) (hv : v ∉ H)
    (hK : ∀ u ∈ insert v H, ∀ w ∈ insert v H, ¬(TG).Adj u w)
    (hC : 0 < C) (hβ : 0 < β) (decay : CheckerboardDecay D p C β) (r : ℕ) :
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H h v
      (checkerboardBallMask v r) ∂gaussianGraphLaw (TG) D p) ≤
        (2 * p * (C * ballShellCost β) * Real.exp (-(β / 2)) ^ r) / (p : ℝ) ^ H.card := by
  let ν := gaussianGraphBornTilt (G := TG) (D := D) H h
  let M := checkerboardBallMask v r
  let W := fun z ↦ frozenInsertion (gaussianGraphRows (G := TG) (D := D) z) H h v
  let E (b : Fin p) z := |Real.log (W z M b) - Real.log (W z Finset.univ b)|
  let B := C * ballShellCost β * Real.exp (-(β / 2)) ^ r
  let f := fun z ↦ 2 * ∑ b, E b z
  have he (b : Fin p) : Integrable (E b) ν ∧ (∫ z, E b z ∂ν) ≤ B :=
    checkerboard_log_error hD h hv hK hC hβ decay r b
  have hi : Integrable f ν :=
    (integrable_finsetSum Finset.univ (fun b _ ↦ (he b).1)).const_mul 2
  have hb : (∫ z, f z ∂ν) ≤ 2 * p * (C * ballShellCost β) * Real.exp (-(β / 2)) ^ r := by
    unfold f
    rw [integral_const_mul, integral_finsetSum _ (fun b _ ↦ (he b).1)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ (he b).2)) (by norm_num : (0 : ℝ) ≤ 2)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, mul_assoc]
    exact le_rfl
  obtain ⟨hM, hmean⟩ := bornHistoryMass_integral_mul H h f hi
  refine le_trans (integral_mono_ae
    (checkerboardFrozenHistoryError_integrable hD H h v hv M) hM ?_)
    (hmean.le.trans (div_le_div_of_nonneg_right hb (by positivity)))
  filter_upwards [checkerboardFrozenWeight_ae_pos hD h hv] with z hz
  have hp (U : Finset TV) (b : Fin p) : 0 < W z U b := div_pos (hz b _) (hz b _)
  have ht := SequentialSampling.finiteTV_normalizedMass_le_sum_log_error _ _
    (hp Finset.univ) (hp M)
  unfold W at ht
  rw [normalizedMass_frozenInsertion _ h hz (Finset.mem_univ v),
      normalizedMass_frozenInsertion _ h hz (mask_omitted v r).1] at ht
  exact mul_le_mul_of_nonneg_left ht (bornHistoryMass_nonneg _ _ _ _)

theorem checkerboardBallStepBound_of_decay (hD : D ≠ 0)
    (color : Set TV) (hc : ∀ u ∈ color, ∀ w ∈ color, ¬(TG).Adj u w)
    (hC : 0 < C) (hβ : 0 < β) (decay : CheckerboardDecay D p C β) (r : ℕ) :
    CheckerboardBallStepBound L D p color r
      (2 * p * (C * ballShellCost β) * Real.exp (-(β / 2)) ^ r) := by
  intro H v hH hv hvH
  have hsub : ∀ u ∈ insert v H, u ∈ color := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact hv
    exact hH h
  have hK : ∀ u ∈ insert v H, ∀ w ∈ insert v H, ¬(TG).Adj u w :=
    fun u hu w hw ↦ hc u (hsub u hu) w (hsub w hw)
  rw [integral_finsetSum _ (fun h _ ↦ checkerboardFrozenHistoryError_integrable
    (G := TG) hD H h v hvH (checkerboardBallMask v r))]
  refine le_trans (Finset.sum_le_sum (fun h _ ↦
    checkerboard_expected_error hD h hvH hK hC hβ decay r)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  rw [mul_div_cancel₀ _ (by positivity : (p : ℝ) ^ H.card ≠ 0)]

end PEPSProofs.ReadoutBorn

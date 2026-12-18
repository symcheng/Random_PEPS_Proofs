import PEPSProofs.CheckerboardEightWindowData

/-! Match the scaled integers to the exact local logarithmic score. The tip
argument is the product of the two second moments before taking the square root. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight



theorem leaf_argument (c : Fin 2) :
    Real.log (argument (if c = 0 then 1 else 2)) =
      2 * (Real.log leafBase + (allowed c : ℝ) * Real.log leafPremium) := by
  have hb : 0 < leafBase := by norm_num [leafBase]
  have hp : 0 < leafPremium := by unfold leafPremium; positivity
  have h : (argument (if c = 0 then 1 else 2) : ℝ) =
      (leafBase * leafPremium ^ (allowed c).toNat) ^ 2 := by
    have hs : leafPremium ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
    fin_cases c <;> norm_num [argument, allowed, leafBase, mul_pow, hs]
  rw [h, Real.log_pow, Real.log_mul hb.ne' (by positivity), Real.log_pow]
  have hc : 0 ≤ allowed c := by unfold allowed; split <;> norm_num
  rw [← Int.cast_natCast (R := ℝ) (allowed c).toNat, Int.toNat_of_nonneg hc]
  norm_num

theorem site_arguments (c : Fin 2) :
    (argument (if c = 0 then 4 else 6) : ℝ) = qSite c ∧
    (argument (if c = 0 then 5 else 7) : ℝ) = 1 - qSite c := by
  fin_cases c <;> norm_num [argument, qSite]

def logPart (c : Fin 2) (w : ReadoutEightWindow) : ℝ :=
  -(Real.log 8) * readoutEightWindowBoundary w / 2 +
    (tip w : ℝ) * (Real.log leafBase + (allowed c : ℝ) * Real.log leafPremium) - localLaw c w

set_option maxHeartbeats 1000000 in
theorem log_part (c : Fin 2) (w : ReadoutEightWindow) :
    ((logTerms c w).map exactTerm).sum = 3200000000000000000 * logPart c w := by
  simp only [logTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exactTerm,
    leaf_argument, (site_arguments c).1, (site_arguments c).2]
  unfold logPart localLaw localSite localPolygon
  norm_num [argument]
  ring

set_option maxHeartbeats 1000000 in
theorem score_eq (c : Fin 2) (w : ReadoutEightWindow) :
    3200000000000000000 * score potential c w =
      10000000000 * (constantPart c w : ℝ) + ((logTerms c w).map exactTerm).sum := by
  rw [log_part]
  unfold score localSpin cost premium scale localCore localEdges leafLog premiumLog
    localArea localEuler logPart constantPart
  push_cast
  ring

theorem local_of_checks (hlog : ∀ i, logTest i) (hw : CheckedWindows) :
    LocalBound potential := by
  intro c w h
  have hu : (upper c w : ℝ) ≤ 3200000000000 := by exact_mod_cast upper_bound hw c w h
  unfold upper at hu
  rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hu
  have hsum := rounded_sum (logTerms c w) hlog
  linarith only [hu, hsum, score_eq c w]

theorem window_of_checks (hlog : ∀ i, logTest i) (hw : CheckedWindows) : WindowBound := by
  exact window_of_local potential_free (local_of_checks hlog hw)

end PEPSProofs.ReadoutBorn.CheckerboardEight

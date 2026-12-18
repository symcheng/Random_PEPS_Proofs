import PEPSProofs.GaugeGroupingNormalColumnAdmissible

/-! Exact coefficient and operator norm for a long reference column. -/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

private theorem longColumnVerticalLabels_reconstruct {X : Type*} {k : ℕ}
    (Q : Fin ((k+1)+1) → X) :
    longColumnVerticalLabels (Q 0) (Q (Fin.last (k+1))) (fun j ↦ Q j.castSucc.succ) = Q := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rfl
  · refine Fin.lastCases ?_ (fun t ↦ ?_) i
    · exact longColumnVerticalLabels_top _ _ _
    · exact longColumnVerticalLabels_internal _ _ _ t

set_option maxHeartbeats 1300000 in
open Classical in
/-- The long reference column embeds each admissible basis input as one distinct
physical and east-virtual basis output. Every other entry vanishes. -/
theorem longColumnMatrix_eq_maskedBasisInclusion {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (x : Fin w) :
    let s := Nat.clog p d
    gaugeColumnMatrix (k := 4*s+6) (longColumnSiteTensor (p := p) (d := d) (by omega) s x) (fun _ ↦ 1) =
      Matrix.of (fun o i ↦ if LongColumnSupported (s := s) i.1 ∧ o = longColumnOutputEmbedding hp x.val i
        then 1 else 0) := by
  classical
  intro s
  ext ⟨east,σ⟩ ⟨west,bottom,top⟩
  let Q₀ := longColumnVerticalExpected hp x.val bottom top
  let V₀ : Fin (4*s+6) → Fin d := fun j ↦ Q₀ j.castSucc.succ
  let Q (V : Fin (4*s+6) → Fin d) := longColumnVerticalLabels bottom top V
  have hbottom : Q₀ 0 = bottom := by
    have he : longColumnInwardBond s false 0 = 0 := longColumnInwardBond_zero s false
    rw [← he]
    unfold Q₀
    rw [longColumnVerticalExpected_inward]
    exact digitRelayAssignment_zero _ _
  have htop : Q₀ (Fin.last (4*s+7)) = top := by
    have he : longColumnInwardBond s true 0 = Fin.last (4*s+7) := longColumnInwardBond_zero s true
    rw [← he]
    unfold Q₀
    rw [longColumnVerticalExpected_inward]
    exact digitRelayAssignment_zero _ _
  have hQV : Q V₀ = Q₀ := by
    have h := longColumnVerticalLabels_reconstruct Q₀
    rw [hbottom,htop] at h
    exact h
  rw [gaugeColumnMatrix_verticalIdentity]
  simp_rw [← longColumnVerticalLabels_north bottom top, ← longColumnVerticalLabels_south bottom top]
  change (∑ V : Fin (4*s+6) → Fin d, ∏ y : Fin (4*s+7),
    longColumnSiteTensor (by omega) s x y (longColumnRowPorts (Q V) west east y) (σ y)) = _
  have hV (V : Fin (4*s+6) → Fin d)
      (h : ∀ y, longColumnSiteTensor (by omega) s x y (longColumnRowPorts (Q V) west east y) (σ y) ≠ 0) :
      V = V₀ := by
    have hQ := longColumnVertical_unique hp x bottom top (Q V) west east σ
      (longColumnVerticalLabels_bottom _ _ _) (longColumnVerticalLabels_top _ _ _) h
    funext j
    exact (longColumnVerticalLabels_internal bottom top V j).symm.trans (congrFun hQ j.castSucc.succ)
  have hOut (V : Fin (4*s+6) → Fin d)
      (h : ∀ y, longColumnSiteTensor (by omega) s x y (longColumnRowPorts (Q V) west east y) (σ y) ≠ 0) :
      LongColumnSupported (s := s) west ∧ (east,σ) = longColumnOutputEmbedding hp x.val (west,bottom,top) := by
    obtain ⟨hwest,heast,hσ⟩ := longColumn_output_unique hp x bottom top (Q V) west east σ
      (longColumnVerticalLabels_bottom _ _ _) (longColumnVerticalLabels_top _ _ _) h
    exact ⟨hwest,Prod.ext heast hσ⟩
  rw [Finset.sum_eq_single V₀]
  · simp only [Matrix.of_apply]
    by_cases he : LongColumnSupported (s := s) west ∧
        (east,σ) = longColumnOutputEmbedding hp x.val (west,bottom,top)
    · rw [ite_eq_left he]
      obtain ⟨hwest,ho⟩ := he
      obtain ⟨hEast,hPhysical⟩ := Prod.mk.inj ho
      change east = west at hEast
      change σ = longColumnPhysicalDigits hp x.val bottom top at hPhysical
      rw [hEast,hPhysical,hQV]
      exact Finset.prod_eq_one fun y _ ↦ longColumnSiteTensor_expected hp x bottom top west hwest y
    · rw [ite_eq_right he]
      by_contra h
      exact he (hOut V₀ (fun y hy ↦ h (Finset.prod_eq_zero (Finset.mem_univ y) hy)))
  · intro V _ hneq
    by_contra h
    exact hneq (hV V (fun y hy ↦ h (Finset.prod_eq_zero (Finset.mem_univ y) hy)))
  · simp

/-- The reference transfer on an ordinary corridor column has norm at most one
independently of the total corridor width. -/
theorem longColumnMatrix_opNorm_le_one {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (x : Fin w) :
    let s := Nat.clog p d
    ‖gaugeColumnMatrix (k := 4*s+6) (longColumnSiteTensor (p := p) (d := d) (by omega) s x) (fun _ ↦ 1)‖ ≤ 1 := by
  classical
  intro s
  rw [longColumnMatrix_eq_maskedBasisInclusion hp x]
  exact l2_opNorm_maskedBasisInclusion (longColumnOutputEmbedding hp x.val) _

end PEPSProofs.GaugeGrouping

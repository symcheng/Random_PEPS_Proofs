import PEPSProofs.CheckerboardNineFourth
import PEPSProofs.ReadoutDeletionEightPlanEarlierEdges

/-! Fourth moments at a site with closed incident legs. Retain the actual
number of measured or traced physical rows for subsequent deletions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)
open CheckerboardNine (Fourth)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {R : Finset V}

theorem fourth_eight : inverseFourth 8 = 512 / 105 ∧ 4 < inverseFourth 8 ∧ inverseFourth 8 ≤ 5 := by
  norm_num [inverseFourth]

theorem conditional_fourth (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B U : Finset V)
    (v : V) (hv : v ∉ U) (F : Finset (IncidentEdge G v)) (hc : BornCommonClosed v U F)
    {f : ℕ} (hf : 4 < f) (h : f ≤ (if v ∈ H then 1 else 2) * D ^ F.card) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 2 v,
      (∫⁻ z, factor H y B (insert v U) U 4
        ((gaussianGraphSplit G D 2 v).symm (r, z)) ∂gaussianGraphSiteLaw G D 2 v) ≤
        ENNReal.ofReal (inverseFourth f) := by
  have hn : f ≤ bornClosedSiteShape (D ^ F.card) (bornSiteProfile H y v) := by
    by_cases hx : v ∈ H <;> simpa [bornClosedSiteShape, bornSiteProfile, hx] using h
  have hb := CheckerboardDirect.factor_moment hD (by decide) H y B U v hv F hc 4
    (Or.inl (by norm_num)) (fun _ ↦ by exact_mod_cast hf.trans_le hn)
  filter_upwards [hb] with r hr
  refine hr.trans ?_
  split
  · exact CheckerboardDirect.fourth_le hf hn
  exact ENNReal.one_le_ofReal.mpr (inverseFourth_one_le (by exact_mod_cast hf))

theorem fourth_closed (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (v : V) (hv : v ∉ R) (F : Finset (IncidentEdge G v)) (hF : ReadoutEightClosedLegs G v R F)
    {f : ℕ} (hf : 4 < f) (h : f ≤ (if v ∈ H then 1 else 2) * D ^ F.card) :
    Fourth G D H y B R (insert v R) (ENNReal.ofReal (inverseFourth f)) := by
  intro E hE he
  let U := Finset.univ \ insert v R
  have hc : BornCommonClosed v U F := by
    intro e he
    obtain ⟨w, hn, hw, hf⟩ := hF e he
    exact ⟨w, hn, fun hu ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hw), hf⟩
  have heq : Finset.univ \ R = insert v U := by
    ext w
    by_cases hw : w = v <;> simp [hw, U, hv]
  rw [heq]
  refine gaussianGraph_weightedFresh_lintegral_le v (factor H y B (insert v U) U 4)
    E (bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _) hE _ ?_
    (conditional_fourth hD H y B U v (by simp [U]) F hc hf h)
  intro r a
  apply he
  intro w hw
  have hne : w ≠ v := by rintro rfl; exact hw (by simp [hv])
  exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, a) ⟨w, hne⟩).trans
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨w, hne⟩).symm

theorem fourth_single (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {v w : V} (hv : v ∉ R) (hw : w ∈ R) (ha : G.Adj v w) :
    Fourth G D H y B R (insert v R) 5 := by
  obtain ⟨F, hF, hc⟩ := readoutEight_earlierLegs (G := G) R v
  have hi : 1 ≤ F.card := hF.symm ▸ readoutEightEarlierDegree_pos R hw ha
  have hd : 8 ≤ D ^ F.card := hD.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < D) hi)
  have hn : 8 ≤ (if v ∈ H then 1 else 2) * D ^ F.card := by split <;> omega
  have hm := fourth_closed (by omega : D ≠ 0) H y B v hv F hc (by decide : 4 < 8) hn
  intro E hE he
  refine (hm E hE he).trans (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_ofNat (n := 5)]
  exact ENNReal.ofReal_le_ofReal (by simpa using fourth_eight.2.2)

end PEPSProofs.ReadoutBorn.CheckerboardEight

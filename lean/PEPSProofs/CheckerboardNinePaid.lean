import PEPSProofs.CheckerboardNineFourth
import PEPSProofs.CheckerboardNineSingleton
import PEPSProofs.ReadoutDeletionEightPlanPerimeter

/-! Combine both denominator estimates, with the sharp single-site cost on each ordinary singleton. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

open TNLean.PEPS (IncidentEdge)

/-- Two weighted estimates, whose costs are combined before the fourth root. -/
def Paid (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (H : Finset V) (y : H → Fin 2) (B R W : Finset V) (k : ℝ) : Prop :=
  ∃ a b : ℝ≥0∞, Fourth G D H y B R W a ∧ Fourth G D ∅ (fun _ ↦ 0) Finset.univ R W b ∧
    a * b ≤ ENNReal.ofReal k ^ (4 : ℕ)

variable {H : Finset V} {y : H → Fin 2} {B R T W : Finset V} {k l : ℝ}

theorem Paid.mono (h : Paid G D H y B R W k) (hle : k ≤ l) : Paid G D H y B R W l := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, ha, hb, h.trans (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hle) _)⟩

theorem Paid.append (hD : D ≠ 0) (hr : R ⊆ T) (ht : T ⊆ W)
    (h₁ : Paid G D H y B R T k) (h₂ : Paid G D H y B T W l) (hk : 0 ≤ k) :
    Paid G D H y B R W (k * l) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h₁
  obtain ⟨c, d, hc, hd, hcd⟩ := h₂
  refine ⟨a * c, b * d, ha.append hD hr ht hc, hb.append hD hr ht hd, ?_⟩
  rw [mul_mul_mul_comm, ENNReal.ofReal_mul hk, mul_pow]
  exact mul_le_mul' hab hcd

theorem paid_empty (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B R : Finset V) :
    Paid G D H y B R R 1 := by
  have h (K : Finset V) (a : K → Fin 2) (X : Finset V) : Fourth G D K a X R R 1 := by
    simpa using fourth_contacts (G := G) hD K a X (Finset.Subset.refl R) (by simp)
  exact ⟨1, 1, h H y B, h ∅ (fun _ ↦ 0) Finset.univ, by simp⟩

theorem fourth_closed (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (v : V) (hv : v ∉ R) (F : Finset (IncidentEdge G v))
    (hF : ReadoutEightClosedLegs G v R F) (hi : 2 ≤ F.card) :
    let n : ℕ := if v ∈ H then 9 ^ F.card else 2 * 9 ^ F.card
    Fourth G D H y B R (R ∪ {v}) (ENNReal.ofReal (inverseFourth n)) := by
  intro n E hE he
  let U := Finset.univ \ insert v R
  have hU : v ∉ U := by simp [U]
  have hC : BornCommonClosed v U F := by
    intro e he
    obtain ⟨w, hn, hw, hf⟩ := hF e he
    exact ⟨w, hn, fun hu ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hw), hf⟩
  have hm : 4 < 9 ^ F.card := lt_of_lt_of_le (by decide : 4 < 9 ^ 2)
    (Nat.pow_le_pow_right (by decide) hi)
  have hn : 4 < n := by unfold n; split <;> omega
  have heq : Finset.univ \ R = insert v U := by
    ext w
    by_cases h : w = v <;> simp [h, U, hv]
  rw [Finset.union_singleton, heq]
  refine gaussianGraph_weightedFresh_lintegral_le v (factor H y B (insert v U) U 4)
    E (bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _) hE _ ?_
    (closed_moment hD H y B U v hU F hC le_rfl (by norm_num)
      (by exact_mod_cast hm) (ENNReal.one_le_ofReal.mpr (inverseFourth_one_le (by exact_mod_cast hn)))
      (fun _ h ↦ CheckerboardDirect.fourth_le hn h))
  intro r a
  apply he
  intro w hw
  have hne : w ≠ v := by rintro rfl; exact hw (by simp [hv])
  exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, a) ⟨w, hne⟩).trans
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨w, hne⟩).symm

theorem paid_single (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (v : V) (hv : v ∉ R) (F : Finset (IncidentEdge G v))
    (hF : ReadoutEightClosedLegs G v R F) (hi : 2 ≤ F.card) (hj : F.card ≤ 4) :
    Paid G D H y B R (R ∪ {v}) (corePrice F.card (({v} : Finset V) ∩ H).card) := by
  let m := (({v} : Finset V) ∩ H).card
  have hm : m ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton _)
  have he : ((if v ∈ H then 9 ^ F.card else 2 * 9 ^ F.card : ℕ) : ℝ) =
      (2 - (m : ℝ)) * 9 ^ F.card := by
    by_cases h : v ∈ H <;> norm_num [h, m]
  have ht : 4 < 2 * (9 : ℝ) ^ F.card := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hi
    linarith
  have ha := fourth_closed hD H y B v hv F hF hi
  have hz := fourth_closed hD ∅ (fun _ ↦ 0) Finset.univ v hv F hF hi
  refine ⟨_, _, ha, hz, ?_⟩
  rw [mul_comm, he]
  simp only [Finset.notMem_empty, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [← ENNReal.ofReal_mul (zero_le_one.trans (inverseFourth_one_le ht)),
    ← ENNReal.ofReal_pow (by unfold corePrice; positivity)]
  exact ENNReal.ofReal_le_ofReal (core_base hi hj hm)

end PEPSProofs.ReadoutBorn.CheckerboardNine

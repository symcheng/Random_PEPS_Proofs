import PEPSProofs.CheckerboardNineClosed
import PEPSProofs.ReadoutDeletionEightPlanTail
import PEPSProofs.BornTiltSupportAssembly

/-! At a leaf there is at least one closed bond. The two physical profiles
cost 128/105 and 32/21 at second order, respectively. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)
open CheckerboardNine (contactCost)
open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

def leafBase : ℝ := 128 / 105

def leafPremium : ℝ := Real.sqrt (5 / 4)

def leafFee (t m : ℕ) : ℝ := leafBase ^ t * leafPremium ^ m

theorem leaf_constants :
    1 ≤ leafBase ∧ 1 ≤ leafPremium ∧
    readoutGammaSecond 16 = leafBase ∧ readoutGammaSecond 8 = leafBase * leafPremium ^ 2 := by
  unfold leafPremium
  rw [Real.sq_sqrt (by norm_num), Real.one_le_sqrt]
  norm_num [readoutGammaSecond, leafBase]

omit [Fintype V] in
theorem leaf_gamma (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2) (v : V)
    {k : ℕ} (hk : 1 ≤ k) :
    let n := bornClosedSiteShape (D ^ k) (bornSiteProfile H y v)
    2 < n ∧ bornGammaMeanMoment n (-2) ≤ ENNReal.ofReal leafBase *
      (if v ∈ H then ENNReal.ofReal leafPremium ^ (2 : ℕ) else 1) := by
  intro n
  obtain ⟨hb, hp, ht, hm⟩ := leaf_constants
  have hd : 8 ≤ D ^ k := hD.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < D) hk)
  by_cases h : v ∈ H
  · have hn : 8 ≤ n := by simpa [n, bornClosedSiteShape, bornSiteProfile, h] using hd
    rw [ite_eq_left h, ← ENNReal.ofReal_pow (zero_le_one.trans hp),
      ← ENNReal.ofReal_mul (zero_le_one.trans hb), ← hm]
    exact ⟨by omega, CheckerboardNine.negative_second (by decide : 2 < 8) hn⟩
  have hn : 16 ≤ n := by
    simpa [n, bornClosedSiteShape, bornSiteProfile, h] using Nat.mul_le_mul_left 2 hd
  rw [ite_eq_right h, mul_one, ← ht]
  exact ⟨by omega, CheckerboardNine.negative_second (by decide : 2 < 16) hn⟩

theorem leaf_step (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2) (B U : Finset V)
    (v : V) (hv : v ∉ U) (F : Finset (IncidentEdge G v)) (hc : BornCommonClosed v U F) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 2 v,
      (∫⁻ z, factor H y B (insert v U) U 2
        ((gaussianGraphSplit G D 2 v).symm (r, z)) ∂gaussianGraphSiteLaw G D 2 v) ≤
        contactCost (ENNReal.ofReal leafBase) v U F *
          (if v ∈ H then ENNReal.ofReal leafPremium ^ (2 : ℕ) else 1) := by
  have ho : 1 ≤ (if v ∈ H then ENNReal.ofReal leafPremium ^ (2 : ℕ) else 1) := by
    split
    · exact one_le_pow₀ (ENNReal.one_le_ofReal.mpr leaf_constants.2.1)
    exact le_rfl
  by_cases h : 0 < F.card
  · obtain ⟨hn, hm⟩ := leaf_gamma hD H y v h
    have hb := CheckerboardDirect.factor_moment (by omega : D ≠ 0) (by decide)
      H y B U v hv F hc 2 (Or.inl (by norm_num)) (fun _ ↦ by exact_mod_cast hn)
    filter_upwards [hb] with r hr
    rw [contactCost, ite_eq_left h]
    refine hr.trans ?_
    split
    · exact hm
    exact one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.mpr leaf_constants.1) ho
  rw [contactCost, ite_eq_right h, ENNReal.top_mul (zero_lt_one.trans_le ho).ne']
  exact Filter.Eventually.of_forall fun _ ↦ le_top

theorem leaf_plan (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {U T : Finset V} (P : BornTiltDeletionPlan G U T)
    (E : gaussianGraphSamples G D 2 → ℝ≥0∞) (hE : Measurable E)
    (he : ∀ x z, (∀ v ∉ U \ T, x v = z v) → E x = E z) :
    (∫⁻ z, E z * factor H y B U T 2 z ∂gaussianGraphLaw G D 2) ≤
      P.cost (contactCost (ENNReal.ofReal leafBase)) *
        (ENNReal.ofReal leafPremium ^ (2 : ℕ)) ^ ((U \ T) ∩ H).card *
        ∫⁻ z, E z ∂gaussianGraphLaw G D 2 := by
  rw [← CheckerboardPlan.cost_adjusted]
  refine bornTiltDeletionPlan_weighted_bound (by omega) (by decide) H H y y B 2 0 _ ?_ P E hE he
  exact fun v A hv F hF ↦ leaf_step hD H y B A v hv F hF

/-- H is the history in the exterior density, K the selected rows in the ratio.
The full trace uses K = ∅ but retains H in the density. -/
theorem leaf_integral (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2)
    (K : Finset V) (a : K → Fin 2) (B S C : Finset V)
    (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S) :
    let W := closedSupportNeighborhood G S
    (∫⁻ z, bornSupportExteriorDensity H y S z *
      factor K a B (Finset.univ \ C) (Finset.univ \ W) 2 z ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal leafBase ^ (W \ C).card *
        (ENNReal.ofReal leafPremium ^ (2 : ℕ)) ^ ((W \ C) ∩ K).card := by
  intro W
  have hp : ∀ v ∈ W \ C, 0 < supportDegree G C v := by
    intro v hv
    rw [CheckerboardPlan.degree_contacts]
    exact readoutEight_earlierDegree_pos_of_support_subset S C hSC hv
  have he : ∀ x z : gaussianGraphSamples G D 2, (∀ v ∉ W \ C, x v = z v) →
      bornSupportExteriorDensity H y S x = bornSupportExteriorDensity H y S z := by
    intro x z h
    exact bornSupportExteriorDensity_congr_off (by omega) (by decide) H y S x z
      fun v hv ↦ h v (fun t ↦ hv (Finset.mem_sdiff.mp t).1)
  have heq : (Finset.univ \ C) \ (Finset.univ \ W) = W \ C := by
    ext u
    simp [and_comm]
  obtain ⟨P, hP⟩ := CheckerboardNine.contact_budget C W hCW hp (ENNReal.ofReal leafBase)
  have hb := leaf_plan hD K a B P _ (bornSupportExteriorDensity_measurable H y S) (by rwa [heq])
  rw [heq, bornSupportExteriorDensity_lintegral (by omega) (by decide), mul_one] at hb
  exact hb.trans (mul_le_mul' hP le_rfl)

end PEPSProofs.ReadoutBorn.CheckerboardEight

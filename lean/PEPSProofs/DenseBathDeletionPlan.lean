import PEPSProofs.BornTiltDeletionRecursion
import PEPSProofs.BornTiltSupportAssembly
import PEPSProofs.ReadoutContourCountFiniteDDilation
import PEPSProofs.ReadoutDeletionNeighborhoodOrder
import PEPSProofs.ReadoutDeletionOrder

/-! Transport the opened-support deletion order to the mixed Born weights.
The entry step is separate because the other hole is absent from the
target network at that step. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj] {D : ℕ}

namespace NativeDeletionPlan

/-- The predecessor legs of the original plan also close in all three
contractions of the localized Born deletion weight. -/
def toBornTiltDeletionPlan {U T : Finset V} (P : NativeDeletionPlan G D U T) :
    BornTiltDeletionPlan G U T :=
  match P with
  | .stop U => .stop U
  | .step v hv S _ hS tail => .step v hv S hS tail.toBornTiltDeletionPlan

omit [Fintype V] in
theorem oneLegCount_le_siteCount {U T : Finset V} (P : NativeDeletionPlan G D U T) :
    P.oneLegCount ≤ P.siteCount := by
  induction P with
  | stop => simp [oneLegCount, siteCount]
  | step v hv S hd hS tail ih =>
    simp only [oneLegCount, siteCount]
    split <;> omega

omit [Fintype V] in
/-- Count single-leg steps and charge every other step at the two-leg
rate. The native plan guarantees at least one closed leg per step. -/
theorem toBornTiltDeletionPlan_cost_le
    (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (C₁ C₂ : ℝ≥0∞)
    (hOne : ∀ v U S, v ∉ U → BornCommonClosed v U S → S.card = 1 → c v U S ≤ C₁)
    (hTwo : ∀ v U S, v ∉ U → BornCommonClosed v U S → 2 ≤ S.card → c v U S ≤ C₂)
    {U T : Finset V} (P : NativeDeletionPlan G D U T) :
    P.toBornTiltDeletionPlan.cost c ≤ C₁ ^ P.oneLegCount * C₂ ^ (P.siteCount - P.oneLegCount) := by
  induction P with
  | stop => simp [toBornTiltDeletionPlan, BornTiltDeletionPlan.cost, oneLegCount, siteCount]
  | @step U T v hv S hd hS tail ih =>
    have hnt := oneLegCount_le_siteCount tail
    by_cases hCard : S.card = 1
    · simp only [toBornTiltDeletionPlan, BornTiltDeletionPlan.cost, oneLegCount, siteCount,
        hCard, ite_true, Nat.add_sub_add_left, pow_add, pow_one, mul_assoc]
      exact mul_le_mul' (hOne v U S hv hS hCard) ih
    · have hPos : 0 < S.card := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hd
        omega
      simp only [toBornTiltDeletionPlan, BornTiltDeletionPlan.cost, oneLegCount, siteCount,
        hCard, ite_false, zero_add]
      have hN : 1 + tail.siteCount - tail.oneLegCount = tail.siteCount - tail.oneLegCount + 1 := by
        omega
      rw [hN, pow_succ, ← mul_assoc, mul_comm _ C₂]
      exact mul_le_mul' (hTwo v U S hv hS (by omega)) ih

end NativeDeletionPlan

/-- Start at the skipped target hole, then follow the opened-support
order on the actual graph. C₂ is charged once per vertex. A one-leg
vertex costs C₁ * C₂ in total, so C₁ only pays the excess. -/
theorem denseBath_bornTiltDeletionPlan_of_rootedPeeling
    {r : V} {W : Finset V} {k : ℕ} (hr : r ∈ W) (hJG : J ≤ G)
    (peeling : RootedPeeling J r W k) (hD : 5 ≤ D)
    (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞) (C₀ C₁ C₂ : ℝ≥0∞)
    (hRoot : c r (Finset.univ.erase r) ∅ ≤ C₀) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hOne : ∀ v U S, v ∉ U → BornCommonClosed v U S → S.card = 1 → c v U S ≤ C₁ * C₂)
    (hTwo : ∀ v U S, v ∉ U → BornCommonClosed v U S → 2 ≤ S.card → c v U S ≤ C₂) :
    ∃ P : BornTiltDeletionPlan G Finset.univ (Finset.univ \ W),
      P.cost c ≤ C₀ * (C₁ ^ k * C₂ ^ W.card) := by
  let U : Finset V := Finset.univ.erase r
  have hrU : r ∉ U := Finset.notMem_erase r _
  have hFull : insert r U = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hOutside : U \ W = Finset.univ \ W := by
    ext v
    by_cases h : v = r
    · subst v
      simp [U, hr]
    · simp [U, h]
  obtain ⟨Q, hCount, hSites⟩ := deletionPlan_of_rootedPeeling hJG peeling U hrU hD
  let P : BornTiltDeletionPlan G (insert r U) (U \ W) :=
    .step r hrU ∅ (by simp [BornCommonClosed]) Q.toBornTiltDeletionPlan
  have hCost : P.cost c ≤ C₀ * (C₁ ^ k * C₂ ^ W.card) := by
    change c r U ∅ * Q.toBornTiltDeletionPlan.cost c ≤ _
    refine mul_le_mul' hRoot ((Q.toBornTiltDeletionPlan_cost_le c (C₁ * C₂) C₂ hOne hTwo).trans ?_)
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le Q.oneLegCount_le_siteCount]
    exact mul_le_mul' (pow_le_pow_right' hC₁ hCount) (pow_le_pow_right' hC₂ hSites)
  rw [← hOutside, ← hFull]
  exact ⟨P, hCost⟩

section Torus

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Given local conditional readout bounds, the cavity factor has the
manuscript's neighborhood size, perimeter, and seam exponents. -/
theorem denseBath_weightedDeletion_lintegral_le
    (hD : 5 ≤ D) (hp : 1 < p) (S X H K : Finset (TorusVertex L L))
    (y : H → Fin p) (a : K → Fin p) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (q l : ℝ) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let G := torusGraph L L
    let W := closedSupportNeighborhood G S
    let b := supportBoundaryCount G S
    ∀ (c : (v : TorusVertex L L) → Finset (TorusVertex L L) → Finset (IncidentEdge G v) → ℝ≥0∞)
      (C₀ C₁ C₂ : ℝ≥0∞), c r (Finset.univ.erase r) ∅ ≤ C₀ → 1 ≤ C₁ → 1 ≤ C₂ →
      (∀ v U T, v ∉ U → BornCommonClosed v U T → T.card = 1 → c v U T ≤ C₁ * C₂) →
      (∀ v U T, v ∉ U → BornCommonClosed v U T → 2 ≤ T.card → c v U T ≤ C₂) →
      (∀ (v : TorusVertex L L) (U : Finset (TorusVertex L L)), v ∉ U →
        ∀ (T : Finset (IncidentEdge G v)), BornCommonClosed v U T →
          ∀ᵐ f ∂gaussianGraphOutsideLaw G D p v,
            (∫⁻ g, bornTiltDeletionWeight H K y a X (insert v U) U q l
              ((gaussianGraphSplit G D p v).symm (f, g)) ∂gaussianGraphSiteLaw G D p v) ≤ c v U T) →
      (∫⁻ z, bornSupportExteriorDensity H y S z *
        bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z
          ∂gaussianGraphLaw G D p) ≤
        C₀ * (C₁ ^ ((b : ℝ) / 2 + 4 + 12 * (S.card : ℝ) / L) * C₂ ^ (S.card + b)) := by
  intro G W b c C₀ C₁ C₂ hRoot hC₁ hC₂ hOne hTwo hStep
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  have hConn : (G.induce (W : Set (TorusVertex L L))).Connected := closedSupportNeighborhood_connected S hS
  have hrW : r ∈ W := Finset.mem_union_left _ hr
  obtain ⟨J, dec, k, hJ, hPeel, hK⟩ := torus_rootedDeletionPeeling W ⟨r, hrW⟩ hConn
  let _ : DecidableRel J.Adj := dec
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hPeel' : @RootedPeeling _ LinearOrder.toDecidableEq J dec r W k :=
    (congrArg (fun h ↦ @RootedPeeling _ h J dec r W k) hDec) ▸ hPeel
  have hBoundary (U : Finset (TorusVertex L L)) := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ d G _ U) hDec
  have hNeighborhood := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @closedSupportNeighborhood (TorusVertex L L) _ d G _ S) hDec
  rw [hBoundary W] at hK
  have hWidth : (supportBoundaryCount G W : ℝ) ≤ (b : ℝ) + 8 + 4 * (S.card : ℝ) / L := by
    have h := torus_closedNeighborhood_perimeter_le S ⟨r, hr⟩ hS
    rw [hNeighborhood, hBoundary W, hBoundary S] at h
    exact h
  have hNodes : W.card ≤ S.card + b := closedSupportNeighborhood_card_le G S
  have hNodes' : (W.card : ℝ) ≤ 5 * (S.card : ℝ) := by
    exact_mod_cast closedSupportNeighborhood_card_le_five_mul G S (fun v ↦ torus_degree_four v)
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hKR : (2 * (k : ℝ) + 4) * L ≤ (supportBoundaryCount G W : ℝ) * L + 4 * W.card := by
    exact_mod_cast hK
  have hLen : (k : ℝ) ≤ (b : ℝ) / 2 + 4 + 12 * (S.card : ℝ) / L := by
    rw [← le_div_iff₀ hL, add_div, mul_div_cancel_right₀ _ hL.ne'] at hKR
    have hWLen := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNodes' (by norm_num : (0 : ℝ) ≤ 4)) hL.le
    simp only [div_eq_mul_inv] at hKR hWidth hWLen ⊢
    nlinarith only [hKR, hWidth, hWLen]
  obtain ⟨P, hCost⟩ := denseBath_bornTiltDeletionPlan_of_rootedPeeling hrW hJ hPeel' hD
    c C₀ C₁ C₂ hRoot hC₁ hC₂ hOne hTwo
  have hD₀ : D ≠ 0 := by omega
  let E := bornSupportExteriorDensity (G := G) (D := D) H y S
  have hOutside (z z' : gaussianGraphSamples G D p)
      (h : ∀ v ∉ Finset.univ \ (Finset.univ \ W), z v = z' v) : E z = E z' := by
    exact bornSupportExteriorDensity_congr_off hD₀ hp H y S z z' (fun v hv ↦ h v (by simpa using hv))
  have hBound := bornTiltDeletionPlan_weighted_bound hD₀ hp H K y a X q l c hStep P E
    (bornSupportExteriorDensity_measurable H y S) hOutside
  rw [bornSupportExteriorDensity_lintegral hD₀ hp H y S, mul_one] at hBound
  refine hBound.trans (hCost.trans ?_)
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ (pow_le_pow_right' hC₂ hNodes))
  rw [← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_of_exponent_le hC₁ hLen

end Torus

end PEPSProofs.ReadoutBorn

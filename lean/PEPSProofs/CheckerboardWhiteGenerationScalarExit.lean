import PEPSProofs.CheckerboardStarWhiteArmAssignments
import PEPSProofs.CheckerboardWhiteGenerationFrontierProduct

/-! The general terminal and spectator prices at an actual black scalar exit
of `fd:prop:checkerwhitegeneration`. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive
open ReadoutBorn

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- The scalar child keeps precisely the new white inputs. Its terminal
traces every earlier cut leg of each of these sites, so the prices depend
only on the number of earlier arrivals. -/
theorem whiteRoot_matrix_armHistory_scalarExit_stopPrice (old : Cut G) (black : X → Bool)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ v, G.degree v ≤ 4)
    (x : X) (hx : black x = false) (J : Finset X) (hJ : J ⊆ old.freshNeighbors x)
    {inputs : X → Finset X} {done : Finset X} {c : Cut G}
    (history : Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (b : X) (hb : b ∉ c.removed) (hBlack : black b = true)
    (K : Finset X) (hK : K ⊆ c.freshNeighbors b) :
    CheckerboardStar.generalStopPrice (c.eraseRoot b K hK false) black =
      if K = ∅ then 0 else
        ∏ v ∈ K, endpointWeight false 1
          ((old.profile v).1 + (old.profile v).2 + (done.filter (G.Adj v)).card) := by
  let child := c.eraseRoot b K hK false
  have hSelected : child.selected = K.image (fun v ↦ (v, b)) := by
    simp [child, Cut.eraseRoot]
  have hWhite {v : X} (hv : v ∈ K) : black v = false := by
    have hAdj := (G.mem_neighborFinset b v).mp (Finset.mem_sdiff.mp (hK hv)).1
    cases h : black v
    · rfl
    · exact (hColor hAdj (hBlack.trans h.symm)).elim
  have hBlackEmpty : child.blackSelected black = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hEdge, hColorEdge⟩ := Cut.mem_blackSelected.mp he
    rw [hSelected] at hEdge
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hEdge
    exact Bool.false_ne_true ((hWhite hv).symm.trans hColorEdge)
  have hEndpoints : child.selected.image Prod.fst = K := by
    rw [hSelected, Finset.image_image]
    change K.image id = K
    exact Finset.image_id
  have hOne : CheckerboardStar.mixedFactor 0 = 1 := by decide +kernel
  change CheckerboardStar.generalStopPrice child black = _
  unfold CheckerboardStar.generalStopPrice
  simp only [hSelected, Finset.image_eq_empty, hBlackEmpty, Finset.card_empty, hOne, one_mul]
  split
  · rfl
  · unfold CheckerboardStar.cutWeightPrices
    rw [hEndpoints]
    change (∏ v ∈ K, CheckerboardStar.weight (black v) (child.profile v).1 (child.profile v).2) = _
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [hWhite hv, ← endpointWeight_eq_star_weight _ _ _
      ((Nat.le_of_add_right_le (child.profile_fresh_sum v).le).trans (hDegree v))]
    rw [old.whiteRoot_matrix_armHistory_scalar_exit black hColor x hx J hJ history b hb hBlack K hK hv]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- At an exit from arm `b`, the black spectators are exactly the original
arms to be processed after `b`. Each keeps its original traced count. -/
theorem spectatorHaar_eq_remaining_blackArms_mul_whiteArmRecipients (old : Cut H)
    (black : V → Bool) (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {u v}, H.Adj u v → black u ≠ black v) (x : V) (hx : black x = false)
    (hxLive : x ∉ old.removed) (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    {inputs : V → Finset V} {done : Finset V} {c : Cut H}
    (history : Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (b : V) (hb : b ∈ J) (hNotDone : b ∉ done) :
    (∏ v ∈ CheckerboardStar.spectators c b, CheckerboardStar.endpointHaar c black v) =
      (∏ a ∈ J \ insert b done, beta true 1 (old.profile a).2) *
      ∏ v : WhiteArmRecipients (old.eraseRoot x J hJ true) black,
        beta false (c.profile v.val).1 (c.profile v.val).2 := by
  have hEdges := old.whiteRoot_armHistory_blackSelected black hWhite hColor x hx J hJ true history
  have hArmBlack {a : V} (ha : a ∈ J) (hNotDoneA : a ∉ done) : black a = true := by
    have hEdge : (a, x) ∈ c.blackSelected black := by
      rw [hEdges]
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha, hNotDoneA⟩)
    exact (Cut.mem_blackSelected.mp hEdge).2
  rw [spectatorHaar_eq_black_mul_whiteArmRecipients _ c black b history (hArmBlack hb hNotDone)]
  congr 1
  have hBlackEndpoints : (c.selected.image Prod.fst).filter (fun v ↦ black v = true) = J \ done := by
    calc
      _ = (c.blackSelected black).image Prod.fst := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Cut.mem_blackSelected]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hBlack⟩
          exact ⟨e, ⟨he, hBlack⟩, rfl⟩
        · rintro ⟨e, ⟨he, hBlack⟩, rfl⟩
          exact ⟨⟨e, he, rfl⟩, hBlack⟩
      _ = _ := by
        rw [hEdges, Finset.image_image]
        change (J \ done).image id = J \ done
        exact Finset.image_id
  have hSet : (CheckerboardStar.spectators c b).filter (fun v ↦ black v = true) =
      J \ insert b done := by
    rw [CheckerboardStar.spectators, Finset.filter_erase, hBlackEndpoints]
    ext v
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  rw [hSet]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  obtain ⟨haJ, haNot⟩ := Finset.mem_sdiff.mp ha
  have haLive : a ∉ done := fun haDone ↦ haNot (Finset.mem_insert_of_mem haDone)
  have hProfile := (old.whiteRoot_armHistory_remaining_arm black hWhite hColor x hx hxLive
    J hJ true history haJ haLive).1
  simp only [CheckerboardStar.endpointHaar, hArmBlack haJ haLive, hProfile, beta_eq_star_haar]

/-- The two terminal estimates bound the same weighted sum over the actual
scalar children. The source estimate is required on every nonempty child
with its inherited deletion history. -/
theorem whiteRoot_matrix_armHistory_scalarExit_sum_le_min (old : Cut H) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {u v}, H.Adj u v → black u ≠ black v) (hDegree : ∀ v, H.degree v ≤ 4)
    (x : V) (hx : black x = false) (hxLive : x ∉ old.removed)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    {inputs : V → Finset V} {done : Finset V} {c : Cut H}
    (history : Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (b : V) (hb : b ∈ J) (hNotDone : b ∉ done)
    (error : Cut H → ℝ) (source : Finset V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hStop : ∀ K (hK : K ⊆ c.freshNeighbors b), error (c.eraseRoot b K hK false) ≤
      M * (CheckerboardStar.generalStopPrice (c.eraseRoot b K hK false) black : ℝ))
    (hSource : ∀ K (hK : K ⊆ c.freshNeighbors b), K ≠ ∅ →
      error (c.eraseRoot b K hK false) ≤ M * source K) :
    let fresh := (old.eraseRoot x J hJ true).freshNeighbors b
    let weighted (row : Finset V → ℝ) := ∑ K ∈ fresh.powerset.erase ∅,
      row K / (6 : ℝ) ^ (fresh.card - K.card)
    (∑ K : CheckerboardStar.Inputs c b,
      error (c.eraseRoot b K.val (Finset.mem_powerset.mp K.property) false) /
        (CheckerboardStar.inputDivisor c b K : ℝ)) ≤
      M * min (weighted fun K ↦ ↑(∏ v ∈ K, endpointWeight false 1
        ((old.profile v).1 + (old.profile v).2 + (done.filter (H.Adj v)).card))) (weighted source) := by
  intro fresh weighted
  let price (K : Finset V) : ℝ := ↑(∏ v ∈ K, endpointWeight false 1
    ((old.profile v).1 + (old.profile v).2 + (done.filter (H.Adj v)).card))
  have hFresh : c.freshNeighbors b = fresh :=
    (old.whiteRoot_armHistory_remaining_arm black hWhite hColor x hx hxLive J hJ true history hb hNotDone).2
  have hBlackEdge : (b, x) ∈ c.blackSelected black := by
    rw [old.whiteRoot_armHistory_blackSelected black hWhite hColor x hx J hJ true history]
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hb, hNotDone⟩)
  obtain ⟨hEdge, hBlack⟩ := Cut.mem_blackSelected.mp hBlackEdge
  have hbLive := (c.valid (b, x) hEdge).2.1
  have hPrice (K : Finset V) (hK : K ⊆ c.freshNeighbors b) :
      error (c.eraseRoot b K hK false) ≤ M * (if K = ∅ then 0 else price K) := by
    have h := hStop K hK
    rw [whiteRoot_matrix_armHistory_scalarExit_stopPrice old black hColor hDegree x hx J hJ
      history b hbLive hBlack K hK] at h
    simpa only [apply_ite (fun q : ℚ ↦ (q : ℝ)), Rat.cast_zero, price] using h
  have hWeighted (row : Finset V → ℝ)
      (hRow : ∀ K (hK : K ⊆ c.freshNeighbors b), K ≠ ∅ →
        error (c.eraseRoot b K hK false) ≤ M * row K) :
      (∑ K : CheckerboardStar.Inputs c b,
        error (c.eraseRoot b K.val (Finset.mem_powerset.mp K.property) false) /
          (CheckerboardStar.inputDivisor c b K : ℝ)) ≤ M * weighted row := by
    let term (K : Finset V) : ℝ := if K ≠ ∅ then row K / (6 : ℝ) ^ (fresh.card - K.card) else 0
    calc
      _ ≤ ∑ K : CheckerboardStar.Inputs c b, M * term K.val := by
        refine Finset.sum_le_sum fun K _ ↦ ?_
        have hK := Finset.mem_powerset.mp K.property
        have hDenom : (CheckerboardStar.inputDivisor c b K : ℝ) =
            (6 : ℝ) ^ (fresh.card - K.val.card) := by
          simp only [CheckerboardStar.inputDivisor, Nat.cast_pow, Nat.cast_ofNat, hFresh]
        by_cases hEmpty : K.val = ∅
        · have h := hPrice K.val hK
          rw [ite_eq_left hEmpty, mul_zero] at h
          simp only [term, ite_eq_right (not_not.mpr hEmpty), mul_zero]
          exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (CheckerboardStar.inputDivisor c b K))
        · rw [hDenom]
          simp only [term, ite_eq_left hEmpty, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hRow K.val hK hEmpty) (by positivity)
      _ = M * weighted row := by
        rw [← Finset.mul_sum]
        congr 1
        change (∑ K : CheckerboardStar.Inputs c b, term K.val) = _
        calc
          _ = ∑ K ∈ (c.freshNeighbors b).powerset, term K := Finset.sum_coe_sort _ _
          _ = _ := by
            rw [hFresh]
            simp only [term, weighted, ← Finset.sum_filter, Finset.filter_ne']
  rw [mul_min_of_nonneg _ _ hM]
  exact le_min (hWeighted price (fun K hK hNonempty ↦ by
    simpa only [ite_eq_right hNonempty] using hPrice K hK))
    (hWeighted source hSource)

end PEPSProofs.CheckerboardWhiteGeneration

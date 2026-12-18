import PEPSProofs.CheckerboardStarStop
import PEPSProofs.CheckerboardWhiteGenerationActualArrival
import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! Identify the white-generation products with the stop and spectator
factors of actual cuts along the arm deletion history. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive
open ReadoutBorn

/-- The certificate and the general stopping price use the same endpoint
weights for every profile of degree at most four. -/
theorem endpointWeight_eq_star_weight (black : Bool) (s t : ℕ) (h : s + t ≤ 4) :
    endpointWeight black s t = CheckerboardStar.weight black s t := by
  have hs : s ≤ 4 := by omega
  have ht : t ≤ 4 := by omega
  interval_cases s <;> interval_cases t <;> first | omega | cases black <;> decide +kernel

/-- The Haar factor used in the certificate agrees with the deletion price. -/
theorem beta_eq_star_haar (black : Bool) (s t : ℕ) :
    beta black s t = CheckerboardStar.haar black s t := by
  by_cases hs : s = 0
  · simp [beta, CheckerboardStar.haar, hs]
  have hPositive : 0 < CheckerboardStar.rows black s t := by
    cases black <;> simp [CheckerboardStar.rows, CheckerboardStar.physicalRows]
  have hDenom : 1 ≤ CheckerboardStar.rows black s t ^ 2 := by
    rw [pow_two]
    exact Nat.mul_pos hPositive hPositive
  have hRows : (if black then 1 else 2) * 6 ^ t * 6 ^ s = CheckerboardStar.rows black s t := by
    cases black <;> simp [CheckerboardStar.rows, CheckerboardStar.physicalRows, pow_add] <;> ring
  have hNum : (if black then 1 else 2) * 6 ^ t * 35 ^ s =
      CheckerboardStar.physicalRows black * 6 ^ t * 35 ^ s := by
    rfl
  simp only [beta, CheckerboardStar.haar, ite_eq_right hs]
  change ((↑((if black then 1 else 2) * 6 ^ t * 35 ^ s : ℕ) : ℚ) /
    ((↑((if black then 1 else 2) * 6 ^ t * 6 ^ s : ℕ) : ℚ) ^ 2 - 1)) = _
  rw [hRows, hNum, Nat.cast_sub hDenom, Nat.cast_pow, Nat.cast_one]

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

private theorem profile_zero_of_not_selected (c : Cut G) {v : X}
    (hv : v ∉ c.selected.image Prod.fst) : (c.profile v).1 = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
    hv (Finset.mem_image.mpr ⟨(v, z), Cut.mem_selectedAt.mp hz, rfl⟩)

/-- The recipient set consists of all surviving white vertices. Unselected
vertices can be included in a frontier product with a neutral factor. -/
private theorem whiteArmRecipients_prod (start c : Cut G) (black : X → Bool)
    {arms done : Finset X} {inputs : X → Finset X}
    (history : Cut.ArmDeletionHistory start arms inputs done c)
    (g : X → ℚ)
    (hOne : ∀ v, (c.profile v).1 = 0 → g v = 1) :
    (∏ v ∈ (c.selected.image Prod.fst).filter (fun v => black v = false), g v) =
      ∏ v : WhiteArmRecipients start black, g v.val := by
  let liveWhite := Finset.univ.filter fun v : X => black v = false ∧ v ∉ start.removed
  have hMem (v : X) : v ∈ liveWhite ↔ black v = false ∧ v ∉ start.removed := by
    simp [liveWhite]
  refine (Finset.prod_subset (s₂ := liveWhite) ?_ ?_).trans (Finset.prod_subtype liveWhite hMem g)
  · intro v hv
    obtain ⟨hvSelected, hvWhite⟩ := Finset.mem_filter.mp hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvSelected
    have hLive := (c.valid e he).2.1
    rw [history.removed_eq] at hLive
    exact (hMem e.1).mpr ⟨hvWhite, fun h => hLive (Finset.mem_union_left _ h)⟩
  · intro v hv hSelected
    apply hOne v (profile_zero_of_not_selected c ?_)
    exact fun he => hSelected (Finset.mem_filter.mpr ⟨he, ((hMem v).mp hv).1⟩)

/-- The stopping value on an all-white continuation is the product
of the recipient weights whenever there is a selected leg. -/
theorem generalStopPrice_eq_whiteArmRecipients (start c : Cut G) (black : X → Bool)
    {arms done : Finset X} {inputs : X → Finset X}
    (history : Cut.ArmDeletionHistory start arms inputs done c)
    (hWhite : c.blackSelected black = ∅) (hDegree : ∀ v, G.degree v ≤ 4) :
    CheckerboardStar.generalStopPrice c black =
      if c.selected = ∅ then 0 else
        ∏ v : WhiteArmRecipients start black, endpointWeight false (c.profile v.val).1 (c.profile v.val).2 := by
  unfold CheckerboardStar.generalStopPrice
  split
  · rfl
  · have hEndpointWhite (v : X) (h : v ∈ c.selected.image Prod.fst) : black v = false := by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      cases hv : black e.1
      · rfl
      · have hBlackEdge : e ∈ c.blackSelected black := Cut.mem_blackSelected.mpr ⟨he, hv⟩
        rw [hWhite] at hBlackEdge
        exact (Finset.notMem_empty e hBlackEdge).elim
    have hOne : CheckerboardStar.mixedFactor 0 = 1 := by decide +kernel
    rw [hWhite, Finset.card_empty, hOne, one_mul]
    change (∏ v ∈ c.selected.image Prod.fst, CheckerboardStar.weight (black v) (c.profile v).1 (c.profile v).2) = _
    calc
      _ = ∏ v ∈ c.selected.image Prod.fst, endpointWeight false (c.profile v).1 (c.profile v).2 := by
        refine Finset.prod_congr rfl fun v hv => ?_
        rw [hEndpointWhite v hv, endpointWeight_eq_star_weight]
        exact (Nat.le_of_add_right_le (c.profile_fresh_sum v).le).trans (hDegree v)
      _ = _ := by
        rw [← Finset.filter_true_of_mem hEndpointWhite]
        exact whiteArmRecipients_prod start c black history _ (fun v h => by simp [endpointWeight, h])

/-- Including the empty branch, the recipient product bounds the all-white
stopping value. -/
theorem generalStopPrice_le_whiteArmRecipients (start c : Cut G) (black : X → Bool)
    {arms done : Finset X} {inputs : X → Finset X}
    (history : Cut.ArmDeletionHistory start arms inputs done c)
    (hWhite : c.blackSelected black = ∅) (hDegree : ∀ v, G.degree v ≤ 4) :
    CheckerboardStar.generalStopPrice c black ≤
      ∏ v : WhiteArmRecipients start black, endpointWeight false (c.profile v.val).1 (c.profile v.val).2 := by
  rw [generalStopPrice_eq_whiteArmRecipients start c black history hWhite hDegree]
  split
  · apply Finset.prod_nonneg
    intro v _
    have hProfile := c.profile_fresh_sum v.val
    have hDegreeV := hDegree v.val
    rw [endpointWeight_eq_star_weight _ _ _ (by omega)]
    unfold CheckerboardStar.weight
    split <;> positivity
  · exact le_rfl

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The white spectator factor at a black deletion is the recipient Haar
product. The other black endpoints retain their own spectator factors. -/
theorem spectatorHaar_eq_black_mul_whiteArmRecipients (start c : Cut H) (black : V → Bool) (x : V)
    {arms done : Finset V} {inputs : V → Finset V}
    (history : Cut.ArmDeletionHistory start arms inputs done c) (hx : black x = true) :
    (∏ v ∈ CheckerboardStar.spectators c x, CheckerboardStar.endpointHaar c black v) =
      (∏ v ∈ (CheckerboardStar.spectators c x).filter (fun v => black v = true),
        CheckerboardStar.endpointHaar c black v) *
      ∏ v : WhiteArmRecipients start black, beta false (c.profile v.val).1 (c.profile v.val).2 := by
  rw [← Finset.prod_filter_mul_prod_filter_not (CheckerboardStar.spectators c x)
    (fun v => black v = true) (CheckerboardStar.endpointHaar c black)]
  congr 1
  have hWhite : (CheckerboardStar.spectators c x).filter (fun v => ¬ black v = true) =
      (c.selected.image Prod.fst).filter (fun v => black v = false) := by
    ext v
    simp only [CheckerboardStar.spectators, Finset.mem_filter, Finset.mem_erase, Bool.not_eq_true]
    exact ⟨fun h => ⟨h.1.2, h.2⟩,
      fun h => ⟨⟨fun hv => Bool.false_ne_true (h.2.symm.trans (hv ▸ hx)), h.1⟩, h.2⟩⟩
  rw [hWhite]
  calc
    _ = ∏ v ∈ (c.selected.image Prod.fst).filter (fun v => black v = false),
        beta false (c.profile v).1 (c.profile v).2 := by
      refine Finset.prod_congr rfl fun v hv => ?_
      simp only [CheckerboardStar.endpointHaar, (Finset.mem_filter.mp hv).2, beta_eq_star_haar]
    _ = _ := whiteArmRecipients_prod start c black history _ (fun v h => by simp [beta, h])

end PEPSProofs.CheckerboardWhiteGeneration

import PEPSProofs.CheckerboardWhiteGenerationSingletonCut
import PEPSProofs.CheckerboardWhiteGenerationScalarExit

/-! Sum the actual scalar exit of `fd:prop:checkerwhitegeneration` over
matrix prefixes at a fixed next black arm. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For a fixed exiting arm, the two terminal bounds aggregate over the
same realized prefix assignments. The general-stop estimate uses a separate
product of scalar factors for each retained subset. The source estimate
shares one product across all subsets. The local scalar tariff and previous
matrix tariffs are common multipliers. -/
theorem whiteRoot_scalarExit_prefixSum_le_min (old : Cut G) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ v, G.degree v ≤ 4)
    (x : V) (hx : black x = false) (hxLive : x ∉ old.removed)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (done : Finset V) (hDone : done ⊆ J) (hBlack : ∀ a ∈ done, black a = true)
    (b : V) (hb : b ∈ J) (hNotDone : b ∉ done)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice))
    (error : Cut G → ℝ) (source : Finset V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hSourceNonneg : ∀ K, 0 ≤ source K)
    (hStop : ∀ choice K (hK : K ⊆ (final choice).freshNeighbors b),
      error ((final choice).eraseRoot b K hK false) ≤
        M * (CheckerboardStar.generalStopPrice ((final choice).eraseRoot b K hK false) black : ℝ))
    (hSource : ∀ choice K (hK : K ⊆ (final choice).freshNeighbors b), K ≠ ∅ →
      error ((final choice).eraseRoot b K hK false) ≤ M * source K)
    (useFar : Bool := false) (prune : Bool := false) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    let fresh := start.freshNeighbors b
    let weighted (row : Finset V → ℝ) := ∑ K ∈ fresh.powerset.erase ∅,
      row K / (6 : ℝ) ^ (fresh.card - K.card)
    let prefixWeight (choice : ArmChoices near) : ℚ :=
      ∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)
    let oldWeight := ∏ v : WhiteArmRecipients start black,
      endpointWeight false (old.profile v.val).1 (old.profile v.val).2
    let later := ∏ a ∈ J \ insert b done, beta true 1 (old.profile a).2
    let skip := prune && skipWhiteEmpty old x J done b
    let factors (extra : V → Bool) := whiteScalarPrice old start black x done extra useFar skip
    let pool := whiteScalarChoices start black done skip
    (∑ choice ∈ pool,
      (prefixWeight choice : ℝ) *
        ((↑(∏ v ∈ CheckerboardStar.spectators (final choice) b,
          CheckerboardStar.endpointHaar (final choice) black v) : ℝ) / (oldWeight : ℝ)) *
        ∑ K : CheckerboardStar.Inputs (final choice) b,
          error ((final choice).eraseRoot b K.val (Finset.mem_powerset.mp K.property) false) /
            (CheckerboardStar.inputDivisor (final choice) b K : ℝ)) ≤
      M * (later : ℝ) *
        min (weighted fun K ↦ (factors fun v ↦ decide (v ∈ K) : ℝ))
          ((factors (fun _ ↦ false) : ℝ) * weighted source) := by
  intro start near fresh weighted prefixWeight oldWeight later skip factors pool
  let available := fresh.powerset.erase ∅
  let children (choice : ArmChoices near) : ℝ := ∑ K : CheckerboardStar.Inputs (final choice) b,
    error ((final choice).eraseRoot b K.val (Finset.mem_powerset.mp K.property) false) /
      (CheckerboardStar.inputDivisor (final choice) b K : ℝ)
  let spectator (choice : ArmChoices near) : ℝ :=
    (↑(∏ v ∈ CheckerboardStar.spectators (final choice) b,
      CheckerboardStar.endpointHaar (final choice) black v) : ℝ) / (oldWeight : ℝ)
  let traceCount (v : V) := (old.profile v).1 + (old.profile v).2 + (done.filter (G.Adj v)).card
  let price (K : Finset V) : ℝ := ↑(∏ v ∈ K, endpointWeight false 1 (traceCount v))
  let ratio (choice : ArmChoices near) (v : V) : ℚ :=
    beta false ((final choice).profile v).1 ((final choice).profile v).2 /
      endpointWeight false (old.profile v).1 (old.profile v).2
  let layer (choice : ArmChoices near) : ℝ :=
    (prefixWeight choice : ℝ) * (↑(∏ v : WhiteArmRecipients start black, ratio choice v.val) : ℝ)
  let total := ∑ choice ∈ pool, (prefixWeight choice : ℝ) * spectator choice * children choice
  change total ≤ _
  have hLater : 0 ≤ (later : ℝ) := by
    apply Rat.cast_nonneg.mpr
    refine Finset.prod_nonneg fun a _ ↦ ?_
    rw [beta_eq_star_haar]
    unfold CheckerboardStar.haar
    split <;> positivity
  have hCommon : 0 ≤ M * (later : ℝ) := mul_nonneg hM hLater
  have hOldWeight : 0 ≤ (oldWeight : ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact Finset.prod_nonneg fun v _ ↦ white_endpointWeight_nonneg _ _
  have hSpectator (choice : ArmChoices near) : 0 ≤ spectator choice := by
    apply div_nonneg _ hOldWeight
    apply Rat.cast_nonneg.mpr
    exact Finset.prod_nonneg fun v _ ↦ CheckerboardStar.endpointHaar_nonneg (final choice) black v
  have hLayer (choice : ArmChoices near) :
      (prefixWeight choice : ℝ) * spectator choice = (later : ℝ) * layer choice := by
    unfold spectator
    rw [spectatorHaar_eq_remaining_blackArms_mul_whiteArmRecipients old black hWhite hColor
      x hx hxLive J hJ (histories choice) b hb hNotDone]
    simp only [layer, ratio, later, oldWeight, Finset.prod_div_distrib, Rat.cast_div, Rat.cast_mul]
    ring
  have hChild (choice : ArmChoices near) : children choice ≤ M * min (weighted price) (weighted source) :=
    whiteRoot_matrix_armHistory_scalarExit_sum_le_min old black hWhite hColor hDegree x hx hxLive
      J hJ (histories choice) b hb hNotDone error source M hM (hStop choice) (hSource choice)
  have hPrefix (row : Finset V → ℝ) (hRow : min (weighted price) (weighted source) ≤ weighted row) :
      total ≤ M * (later : ℝ) * ∑ choice ∈ pool, layer choice * weighted row := by
    unfold total
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun choice _ ↦ ?_
    calc
      _ ≤ (prefixWeight choice : ℝ) * spectator choice * (M * weighted row) :=
        mul_le_mul_of_nonneg_left ((hChild choice).trans (mul_le_mul_of_nonneg_left hRow hM))
          (mul_nonneg (by
            apply Rat.cast_nonneg.mpr
            exact Finset.prod_nonneg fun _ _ ↦ by positivity) (hSpectator choice))
      _ = _ := by rw [hLayer]; ring
  have hTariff (extra : V → Bool) (he : ∀ v, extra v = true → v ∈ fresh) :
      (∑ choice ∈ pool, (prefixWeight choice : ℝ) *
        (↑(∏ v : WhiteArmRecipients start black, ratio choice v.val *
          if extra v.val then endpointWeight false 1 (traceCount v.val) else 1) : ℝ)) ≤
        (factors extra : ℝ) := by
    have hs : skip = true → CheckerboardStar.spectators old x = ∅ :=
      fun h ↦ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).1
    have h := whiteScalarChoices_bound old black hColor x hx J hJ done hDone hBlack hDegree
      b hb hNotDone extra he final histories useFar skip hs
    exact_mod_cast h
  have hRecipients (K : Finset V) (hK : K ∈ available) :
      (∏ v ∈ K, endpointWeight false 1 (traceCount v)) =
        ∏ v : WhiteArmRecipients start black,
          if v.val ∈ K then endpointWeight false 1 (traceCount v.val) else 1 := by
    let whites := Finset.univ.filter fun v : V ↦ black v = false ∧ v ∉ start.removed
    have hMem (v : V) : v ∈ whites ↔ black v = false ∧ v ∉ start.removed := by simp [whites]
    have hbBlack : black b = true := by
      have hEdge : (b, x) ∈ start.blackSelected black := by
        rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ true]
        exact Finset.mem_image_of_mem _ hb
      exact (Cut.mem_blackSelected.mp hEdge).2
    rw [← Finset.prod_subtype whites hMem (fun v ↦ if v ∈ K then endpointWeight false 1 (traceCount v) else 1),
      ← Finset.prod_filter]
    have hSet : (whites.filter fun v ↦ v ∈ K) = K := by
      ext v
      rw [Finset.mem_filter]
      refine ⟨And.right, fun hv ↦ ⟨?_, hv⟩⟩
      have hvFresh := Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2 hv
      obtain ⟨hvNear, hvLive⟩ := Finset.mem_sdiff.mp hvFresh
      have hvAdj := (G.mem_neighborFinset b v).mp hvNear
      apply (hMem v).mpr
      refine ⟨?_, hvLive⟩
      cases h : black v
      · rfl
      · exact (hColor hvAdj (hbBlack.trans h.symm)).elim
    rw [hSet]
  have hFixedStop (K : Finset V) (hK : K ∈ available) :
      (∑ choice ∈ pool, layer choice * price K) ≤ (factors fun v ↦ decide (v ∈ K) : ℝ) := by
    have h := hTariff (fun v ↦ decide (v ∈ K)) fun v hv ↦
      Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2 (of_decide_eq_true hv)
    refine le_trans ?_ h
    apply le_of_eq
    refine Finset.sum_congr rfl fun choice _ ↦ ?_
    simp only [layer, price, hRecipients K hK, mul_assoc, ← Rat.cast_mul,
      ← Finset.prod_mul_distrib, decide_eq_true_eq]
  have hStopRows : (∑ choice ∈ pool, layer choice * weighted price) ≤
      weighted (fun K ↦ (factors fun v ↦ decide (v ∈ K) : ℝ)) := by
    calc
      _ = ∑ choice ∈ pool, ∑ K ∈ available,
          layer choice * price K / (6 : ℝ) ^ (fresh.card - K.card) := by
        simp only [weighted, available, Finset.mul_sum, ← mul_div_assoc]
      _ = ∑ K ∈ available, ∑ choice ∈ pool,
          layer choice * price K / (6 : ℝ) ^ (fresh.card - K.card) := Finset.sum_comm
      _ ≤ _ := by
        change (∑ K ∈ available, _) ≤ ∑ K ∈ available, _
        simp only [← Finset.sum_div]
        exact Finset.sum_le_sum fun K hK ↦ div_le_div_of_nonneg_right (hFixedStop K hK) (by positivity)
  have hSourceRows : (∑ choice ∈ pool, layer choice * weighted source) ≤
      (factors (fun _ ↦ false) : ℝ) * weighted source := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right
    · simpa only [layer, Bool.false_eq_true, ite_false, mul_one] using
        hTariff (fun _ ↦ false) (fun _ h ↦ Bool.false_ne_true h |>.elim)
    · exact Finset.sum_nonneg fun K _ ↦ div_nonneg (hSourceNonneg K) (by positivity)
  rw [mul_min_of_nonneg _ _ hCommon]
  exact le_min
    ((hPrefix price (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left hStopRows hCommon))
    ((hPrefix source (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hSourceRows hCommon))

end PEPSProofs.CheckerboardWhiteGeneration

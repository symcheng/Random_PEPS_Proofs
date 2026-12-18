import PEPSProofs.CheckerboardWhiteGenerationPathSum
import PEPSProofs.CheckerboardWhiteGenerationScalarPrefix

/-! Bound one scalar layer of the actual white-generation tree by the
smaller of the two certified scalar prefix sums. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive ReadoutBorn

variable {X : Type*} [Fintype X] [LinearOrder X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- The scalar mass at a fixed depth sums the actual scalar exits at that
depth. Each prefix uses the same exiting arm and retains the genuine
spectator factors and child divisors. -/
theorem scalarMass_le_whiteArm_factors (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b)
    (hDegree : ∀ v, G.degree v ≤ 4) (x : X) (hx : black x = false) (hxLive : x ∉ old.removed)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x)
    (hSelected : J ⊆ (old.eraseRoot x J hJ true).selected.image Prod.fst)
    (hIndependent : ∀ v ∈ J, ∀ u ∈ J, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation (old.eraseRoot x J hJ true) J (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation (old.eraseRoot x J hJ true) J 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s)
    (remaining removed : ℕ)
    (initial : ArmContinuation (old.eraseRoot x J hJ true) J (remaining + 1 + removed))
    (hInitial : initial.done = ∅)
    (b : X) (hb : b ∈ J) (hbFresh : b ∉ ArmContinuation.scheduledDone J pick removed initial.done)
    (error : Cut G → ℝ) (source : Finset X → ℝ) (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hSourceNonneg : ∀ K, 0 ≤ source K)
    (useFar : Bool := false) (prune : Bool := false)
    (hZero : ∀ s, s.done = ArmContinuation.scheduledDone J pick removed initial.done →
      prune = true → CheckerboardStar.spectators s.cut b = ∅ → scalar remaining s = 0 := by simp) :
    let start := old.eraseRoot x J hJ true
    let done := ArmContinuation.scheduledDone J pick removed initial.done
    let r := ArmContinuation.tree start J hSelected hIndependent pick matrix hMatrix scalar hScalar
      terminal hTerminal
    let W := ∏ v : WhiteArmRecipients start black,
      endpointWeight false (old.profile v.val).1 (old.profile v.val).2
    let later := ∏ a ∈ J \ insert b done, beta true 1 (old.profile a).2
    let fresh := start.freshNeighbors b
    let weighted (price : Finset X → ℝ) := ∑ K ∈ fresh.powerset.erase ∅,
      price K / (6 : ℝ) ^ (fresh.card - K.card)
    let skip := prune && skipWhiteEmpty old x J done b
    let factors (extra : X → Bool) := whiteScalarPrice old start black x done extra useFar skip
    (∀ s : ArmContinuation start J (remaining + 1), s.done = done →
      scalar remaining s ≤ B * (↑(∏ v ∈ CheckerboardStar.spectators s.cut b,
        CheckerboardStar.endpointHaar s.cut black v) : ℝ) *
        ∑ K : CheckerboardStar.Inputs s.cut b,
          error (s.cut.eraseRoot b K.val (Finset.mem_powerset.mp K.property) false) /
            (CheckerboardStar.inputDivisor s.cut b K : ℝ)) →
    (∀ s : ArmContinuation start J (remaining + 1), s.done = done →
      ∀ K (hK : K ⊆ s.cut.freshNeighbors b),
        error (s.cut.eraseRoot b K hK false) ≤
          M * (CheckerboardStar.generalStopPrice (s.cut.eraseRoot b K hK false) black : ℝ)) →
    (∀ s : ArmContinuation start J (remaining + 1), s.done = done →
      ∀ K (hK : K ⊆ s.cut.freshNeighbors b), K ≠ ∅ → error (s.cut.eraseRoot b K hK false) ≤ M * source K) →
    r.scalarMass (remaining + 1 + removed) initial ⟨removed, by omega⟩ ≤
      (∏ a ∈ done, matrix a) * (B * (W : ℝ)) *
        (M * (later : ℝ) * min (weighted fun K ↦ (factors fun v ↦ decide (v ∈ K) : ℝ))
          ((factors (fun _ ↦ false) : ℝ) * weighted source)) := by
  intro start done r W later fresh weighted skip factors hLocal hStop hSource
  have hBlack (a : X) (ha : a ∈ J) : black a = true := by
    have he : (a, x) ∈ start.blackSelected black := by
      rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ true]
      exact Finset.mem_image_of_mem _ ha
    exact (Cut.mem_blackSelected.mp he).2
  have hPaths := ArmContinuation.prefixMass_eq_sum_whiteArmChoices start J hSelected hIndependent pick
    matrix hMatrix scalar hScalar terminal hTerminal black hColor hBlack (remaining + 1) removed initial hInitial
  have hDone : ArmContinuation.scheduledDone J pick removed initial.done \ initial.done = done := by
    simp only [done, hInitial, Finset.sdiff_empty]
  dsimp only at hPaths
  rw [hDone] at hPaths
  obtain ⟨final, hHistory, hMass⟩ := hPaths
  have hDoneSub : done ⊆ J := (hHistory (fun _ => ∅)).2.done_subset
  have hW : 0 < (W : ℝ) := by
    apply Rat.cast_pos.mpr
    apply Finset.prod_pos
    intro v _
    have hProfile := old.profile_fresh_sum v.val
    have hDim := hDegree v.val
    exact white_endpointWeight_pos (by omega)
  have hBound := whiteRoot_scalarExit_prefixSum_le_min old black hWhite hColor hDegree x hx hxLive J hJ
    done hDoneSub (fun a ha => hBlack a (hDoneSub ha)) b hb hbFresh (fun choice => (final choice).cut)
    (fun choice => (hHistory choice).2) error source M hM hSourceNonneg
    (fun choice => hStop (final choice) (hHistory choice).1)
    (fun choice => hSource (final choice) (hHistory choice).1) useFar prune
  rw [BlackArmTree.scalarMass_eq_prefixMass]
  change (ArmContinuation.tree start J hSelected hIndependent pick matrix hMatrix scalar hScalar terminal
    hTerminal).prefixMass (remaining + 1) removed initial (scalar remaining) ≤ _
  rw [hMass (scalar remaining), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun a _ => hMatrix a)
  have hSum := whiteScalarChoices_sum_eq old black x J hJ done b hIndependent
    (fun z ↦ (final z).cut) (fun z ↦ (hHistory z).2)
    (fun z ↦ (∏ a : ↥done, 1 / (6 : ℝ) ^ ((start.freshNeighbors a.val).card -
      (whiteArmInputFinsets start black done z a.val).card)) * scalar remaining (final z)) prune
    (fun z hp hs ↦ mul_eq_zero_of_right _ (hZero _ (hHistory z).1 hp hs))
  rw [hSum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hBound (mul_nonneg hB hW.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun choice _ => ?_
  refine (mul_le_mul_of_nonneg_left (hLocal (final choice) (hHistory choice).1)
    (Finset.prod_nonneg fun _ _ => by positivity)).trans_eq ?_
  have hWeightNonzero : (∏ v : WhiteArmRecipients (old.eraseRoot x J hJ true) black,
      (endpointWeight false (old.profile v.val).1 (old.profile v.val).2 : ℝ)) ≠ 0 := by
    simpa only [W, start, Rat.cast_prod] using hW.ne'
  dsimp only [start, W]
  push_cast
  field_simp [hWeightNonzero]

end PEPSProofs.CheckerboardWhiteGeneration

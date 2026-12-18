import PEPSProofs.CheckerboardArmSource
import PEPSProofs.CheckerboardWhiteGenerationScalarMass

/-! Summed scalar exits at a fixed black deletion on the original torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def cbArmScalarRate (a : Cut (TG)) (b : TV) : ℝ :=
  if a.freshNeighbors b = ∅ then 0 else (scalarPrice true (a.profile b).1 (a.profile b).2 : ℝ)

omit [Fact (2 < L)] in
theorem cbArm_scalar_rate_nonneg (a : Cut (TG)) (b : TV) :
    0 ≤ cbArmScalarRate a b := by
  unfold cbArmScalarRate
  split
  · exact le_rfl
  · exact (cbGeneration_prices_nonneg _ _ _).2

omit [Fact (2 < L)] in
theorem cbArm_scalar_local {a : Cut (TG)} {arms : Finset TV}
    (hs : arms ⊆ a.selected.image Prod.fst)
    (hi : ∀ v ∈ arms, ∀ u ∈ arms, ¬ (TG).Adj v u)
    (black : TV → Bool) (f : Cut (TG) → ℝ) (hf : ∀ c, 0 ≤ f c)
    (n : ℕ) (s : ArmContinuation a arms (n + 1)) (b : ↥(arms \ s.done)) :
    cbArmExit s.cut black b.val f ≤
      cbArmScalarRate a b.val * (↑(∏ v ∈ spectators s.cut b.val, endpointHaar s.cut black v) : ℝ) *
        ∑ K : Inputs s.cut b.val,
          f (s.cut.eraseRoot b.val K.val (Finset.mem_powerset.mp K.property) false) /
            (inputDivisor s.cut b.val K : ℝ) := by
  have hh : ∀ K : Inputs s.cut b.val, s.cut.eraseRoot b.val K.val
      (Finset.mem_powerset.mp K.property) false = s.cut.child b.val K.val false :=
    fun K ↦ (s.cut.child_eq_eraseRoot _ K.val _ _).symm
  simp only [hh, Rat.cast_prod, mul_assoc]
  change _ ≤ cbArmScalarRate a b.val *
    (cbWardSpectatorFactor s.cut black b.val * cbArmInput s.cut b.val false f)
  unfold cbArmExit
  split
  · exact mul_nonneg (cbArm_scalar_rate_nonneg _ _)
      (mul_nonneg (cbWard_spectator_nonneg _ _ _) (cbArm_input_nonneg _ _ _ hf))
  · rename_i h
    have hne := (not_or.mp h).1
    rw [cbArm_fresh hi s b] at hne
    rw [cbArmScalarRate, ite_eq_right hne, cbArm_profile hs hi s b]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_schedule_card (arms : Finset TV)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (k : ℕ) (done : Finset TV) :
    (arms \ ArmContinuation.scheduledDone arms pick k done).card =
      (arms \ done).card - k := by
  induction k generalizing done with
  | zero => rfl
  | succ k ih =>
    rw [ArmContinuation.scheduledDone]
    split
    · rename_i h
      rw [ih, Finset.sdiff_insert, Finset.card_erase_of_mem (pick _ h).property]
      omega
    · rename_i h
      simp [Finset.not_nonempty_iff_eq_empty.mp h]

def cbArmFactors (c a : Cut (TG)) (black : TV → Bool) (x : TV) (done : Finset TV)
    (extra : TV → Bool) : ℚ :=
  whiteScalarFactors c a black x done extra true

def cbArmScalarProduct (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (done : Finset TV) (b : TV) : ℝ :=
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let W := ∏ v : WhiteArmRecipients a black,
    endpointWeight false (c.profile v.val).1 (c.profile v.val).2
  let later := ∏ v ∈ J.val \ insert b done, beta true 1 (c.profile v).2
  let factors (extra : TV → Bool) := whiteScalarPrice c a black x done extra true
    (skipWhiteEmpty c x J.val done b)
  let fresh := a.freshNeighbors b
  (∏ v ∈ done, cbArmBase a v) * (cbArmScalarRate a b * (W : ℝ)) *
    ((later : ℝ) * min (cbArmWeighted fresh fun K ↦ (factors fun v ↦ decide (v ∈ K) : ℝ))
      ((factors (fun _ ↦ false) : ℝ) * cbArmWeighted fresh (cbArmSource false b)))

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_pick_eq (arms : Finset TV) (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    {done prior : Finset TV} (h : done = prior)
    (hd : (arms \ done).Nonempty) (hp : (arms \ prior).Nonempty) :
    (pick (arms \ done) hd).val = (pick (arms \ prior) hp).val := by
  subst prior
  rfl

theorem cbArm_scalar_prefix (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (n k : ℕ) (initial : ArmContinuation (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true)
      J.val (n + 1 + k)) (hi : initial.done = ∅)
    (hne : (J.val \ ArmContinuation.scheduledDone J.val pick k initial.done).Nonempty) :
    let black := checkerboardSevenBlack hEven phase
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    let done := ArmContinuation.scheduledDone J.val pick k initial.done
    let b := pick (J.val \ done) hne
    (cbArmCostTree h.1 h.2.1 pick black cost hn).scalarMass (n + 1 + k) initial ⟨k, by omega⟩ ≤
      cbArmScalarProduct c black x J done b.val := by
  intro black h cost hn done b
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let r := cbArmCostTree h.1 h.2.1 pick black cost hn
  obtain ⟨hb, hf⟩ := Finset.mem_sdiff.mp b.property
  have hz (s : ArmContinuation a J.val (n + 1)) (he : s.done = done)
      (hs : spectators s.cut b.val = ∅) : r.scalar n s = 0 := by
    change cbArmExit s.cut black (pick (J.val \ s.done) s.remaining_nonempty).val (cost n) = 0
    rw [cbArm_pick_eq J.val pick he s.remaining_nonempty hne]
    simp [cbArmExit, show spectators s.cut (pick (J.val \ done) hne).val = ∅ from hs]
  have ht := scalarMass_le_whiteArm_factors c black hw (checkerboardSevenBlack_adj hEven phase)
    (fun v ↦ (torus_degree_four v).le) x (cbArm_white hEven phase c hw x hx)
    (c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx)) J.val (Finset.mem_powerset.mp J.property)
    h.1 h.2.1 pick (cbArmBase a) (cbArm_base_nonneg a) r.scalar r.scalar_nonneg r.terminal
    r.terminal_nonneg n k initial hi b.val hb hf (cost n) (cbArmSource false b.val)
    1 (cbArmScalarRate a b.val) zero_le_one (cbArm_scalar_rate_nonneg _ _) (cbArm_source_nonneg _ _) true true
    (fun s he _ ↦ hz s he)
  simp only [one_mul, Bool.true_and] at ht
  refine ht ?_ ?_ ?_
  · intro s he
    let y : ↥(J.val \ s.done) := ⟨b.val, he.symm ▸ b.property⟩
    have hp := cbArm_pick_eq J.val pick he s.remaining_nonempty hne
    change cbArmExit s.cut black (pick (J.val \ s.done) s.remaining_nonempty).val (cost n) ≤ _
    rw [hp]
    exact cbArm_scalar_local h.1 h.2.1 black _ (hn n) n s y
  · intro s _ K hK
    have hn' := Finset.card_le_card (Finset.sdiff_subset (s := J.val) (t := s.done))
    rw [s.count_remaining] at hn'
    exact cbArm_terminal hEven phase R B d _ n hd (cbArm_card c x hx J) (by omega) hstop _
      (cbArm_black_traced hEven phase s.cut b.val (h.2.2 _ hb) K hK)
  · intro s he K hK hne'
    let y : ↥(J.val \ s.done) := ⟨b.val, he.symm ▸ b.property⟩
    exact cbArm_black_source hEven phase R B d c hw x hx J hd hstar n s y K hK hne'

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_schedule_live (arms : Finset TV) (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (i : Fin arms.card) :
    (arms \ ArmContinuation.scheduledDone arms pick i.val ∅).Nonempty := by
  rw [← Finset.card_pos, cbArm_schedule_card, Finset.sdiff_empty]
  exact Nat.sub_pos_of_lt i.isLt

def cbArmLayer (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (i : Fin J.val.card) :=
  let done := ArmContinuation.scheduledDone J.val pick i.val ∅
  cbArmScalarProduct c black x J done (pick (J.val \ done) (cbArm_schedule_live J.val pick i)).val

/-- The scalar at each depth is bounded by the minimum of the summed general
and shape-specific alternatives. Both use the very same geometric schedule. -/
theorem cbArm_torus_scalar (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (i : Fin J.val.card) :
    let black := checkerboardSevenBlack hEven phase
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    (cbArmCostTree h.1 h.2.1 pick black cost hn).scalarMass J.val.card
        (ArmContinuation.initial a J.val) i ≤ cbArmLayer c black x J pick i := by
  intro black a h cost hn
  let r := cbArmCostTree h.1 h.2.1 pick black cost hn
  have bound (m n : ℕ) (hm : m = n + 1 + i.val)
      (initial : ArmContinuation a J.val m) (hi : initial.done = ∅) :
      r.scalarMass m initial ⟨i.val, by omega⟩ ≤ cbArmLayer c black x J pick i := by
    subst m
    have he : (J.val \ ArmContinuation.scheduledDone J.val pick i.val initial.done).Nonempty := by
      rw [hi]
      exact cbArm_schedule_live J.val pick i
    have hu := cbArm_scalar_prefix hEven phase R B d c hw x hx J pick hd hstop hstar n i.val initial hi he
    dsimp only at hu
    simp only [hi] at hu
    rw [cbArm_pick_eq J.val pick
      (congrArg (ArmContinuation.scheduledDone J.val pick i.val) hi) he (cbArm_schedule_live J.val pick i)] at hu
    exact hu
  exact bound _ (J.val.card - 1 - i.val) (by omega) (ArmContinuation.initial a J.val) rfl

end PEPSProofs.ReadoutBorn

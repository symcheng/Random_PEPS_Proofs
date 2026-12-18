import PEPSProofs.CheckerboardWhiteGenerationEmptyScalar
import PEPSProofs.CheckerboardWhiteGenerationSingletonHistory

/-! Empty-prefix subtraction for the scalar price on an actual singleton cut. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive ReadoutBorn
open ReadoutBorn.CheckerboardStar (spectators)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The only selected endpoint was the white root, which is gone. -/
theorem singleton_recipient_zero (old : Cut G) (black : V → Bool) (x : V)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (hs : spectators old x = ∅) (v : WhiteArmRecipients (old.eraseRoot x J hJ true) black) :
    (old.profile v.val).1 = 0 := by
  have hn : v.val ≠ x := fun h ↦ v.property.2 (Finset.mem_insert.mpr (Or.inl h))
  apply Finset.card_eq_zero.mpr
  refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
  have hv : v.val ∈ spectators old x :=
    Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem Prod.fst (Cut.mem_selectedAt.mp hw)⟩
  exact Finset.notMem_empty _ (hs ▸ hv)

theorem whiteArm_trace_cap (old : Cut G) (x : V)
    (arms : Finset V) (hs : arms ⊆ old.freshNeighbors x) (v : V) (hv : G.degree v ≤ 4) :
    (old.profile v).2 + (arms.filter (G.Adj v)).card ≤ 4 := by
  have hSub : arms.filter (G.Adj v) ⊆ old.freshNeighbors v := by
    intro a ha
    obtain ⟨ham, hadj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset v a).mpr hadj, (Finset.mem_sdiff.mp (hs ham)).2⟩
  have hn := Finset.card_le_card hSub
  have hp := old.profile_fresh_sum v
  omega

theorem singleton_actual_choice (old : Cut G) (black : V → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) (done : Finset V)
    (hBlack : ∀ b ∈ done, black b = true) (hs : spectators old x = ∅) (extra : V → Bool)
    (choice : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done)) (c : Cut G)
    (history : Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
      (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done c) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    ((∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
      (whiteArmInputFinsets start black done choice a.val).card)) *
      ∏ v : WhiteArmRecipients start black,
        (beta false (c.profile v.val).1 (c.profile v.val).2 /
          endpointWeight false (old.profile v.val).1 (old.profile v.val).2) *
          if extra v.val then endpointWeight false 1
            ((old.profile v.val).1 + (old.profile v.val).2 + (done.filter (G.Adj v.val)).card) else 1) =
      whiteSingletonScalarChoice near (fun v ↦ (old.profile v.val).2) (fun v ↦ extra v.val) choice := by
  intro start near
  unfold whiteSingletonScalarChoice
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  · intro a _
    rw [whiteArmIncidence_fresh_card start black done hColor a (hBlack a.val a.property),
      whiteArmInputFinsets_card]
  · intro v _
    rw [whiteArmTerminal_profile old black hColor x hx J hJ done choice history hBlack v]
    have hOne : endpointWeight false 0 (old.profile v.val).2 = 1 := rfl
    simp only [singleton_recipient_zero old black x J hJ hs v, Nat.zero_add, hOne,
      div_one, singletonExit, whiteArmIncidence_arrival_card, near]
    rfl

def whiteScalarFactors (old start : Cut G) (black : V → Bool) (x : V)
    (done : Finset V) (extra : V → Bool) (useFar : Bool) : ℚ :=
  ∏ v : WhiteArmRecipients start black,
    recipientScalarFactor useFar (old.profile v.val).1 (old.profile v.val).2
      ((old.cutNeighbors x).filter (G.Adj v.val)).card
      ((old.freshNeighbors x).filter (G.Adj v.val)).card
      (done.filter (G.Adj v.val)).card (extra v.val)

/-- The subtracted price uses the *lower* number of previously traced
legs, both for the empty coefficient and for a retained exit input. -/
def whiteScalarOmitted (old start : Cut G) (black : V → Bool) (x : V)
    (done : Finset V) (extra : V → Bool) : ℚ :=
  (∏ a : ↥done, 1 / (6 : ℚ) ^ (start.freshNeighbors a.val).card) *
    ∏ v : WhiteArmRecipients start black,
      singletonExit ((old.cutNeighbors x).filter (G.Adj v.val)).card
        (done.filter (G.Adj v.val)).card (extra v.val)

theorem singleton_extra_cap (old : Cut G) (black : V → Bool) (x : V)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (done : Finset V) (hDone : done ⊆ J) (b : V) (hb : b ∈ J) (hNotDone : b ∉ done)
    (v : WhiteArmRecipients (old.eraseRoot x J hJ true) black)
    (hv : v.val ∈ (old.eraseRoot x J hJ true).freshNeighbors b) (hDegree : G.degree v.val ≤ 4) :
    1 + ((old.profile v.val).2 + (done.filter (G.Adj v.val)).card) ≤ 4 := by
  have hsub : insert b done ⊆ old.freshNeighbors x :=
    (Finset.insert_subset hb hDone).trans hJ
  have hcap := whiteArm_trace_cap old x _ hsub v.val hDegree
  have hadj := ((G.mem_neighborFinset b v.val).mp (Finset.mem_sdiff.mp hv).1).symm
  have hn : b ∉ done.filter (G.Adj v.val) := fun h ↦ hNotDone (Finset.mem_filter.mp h).1
  rw [Finset.filter_insert, ite_eq_left hadj, Finset.card_insert_of_notMem hn] at hcap
  omega

theorem singleton_actual_sum (old : Cut G) (black : V → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) (done : Finset V)
    (hDone : done ⊆ J) (hBlack : ∀ b ∈ done, black b = true) (hDegree : ∀ v, G.degree v ≤ 4)
    (b : V) (hb : b ∈ J) (hNotDone : b ∉ done)
    (extra : V → Bool) (he : ∀ v, extra v = true → v ∈ (old.eraseRoot x J hJ true).freshNeighbors b)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice)) (useFar : Bool)
    (hs : spectators old x = ∅) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    (∑ choice ∈ (Finset.univ : Finset (ArmChoices near)).erase (fun _ ↦ ∅),
      (∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)) *
        ∏ v : WhiteArmRecipients start black,
          (beta false ((final choice).profile v.val).1 ((final choice).profile v.val).2 /
            endpointWeight false (old.profile v.val).1 (old.profile v.val).2) *
            if extra v.val then endpointWeight false 1
              ((old.profile v.val).1 + (old.profile v.val).2 + (done.filter (G.Adj v.val)).card) else 1) ≤
      whiteScalarFactors old start black x done extra useFar -
        whiteScalarOmitted old start black x done extra := by
  intro start near
  let trace (v : WhiteArmRecipients start black) := (old.profile v.val).2
  let lower (v : WhiteArmRecipients start black) := ((old.cutNeighbors x).filter (G.Adj v.val)).card
  let incident (v : WhiteArmRecipients start black) := ((old.freshNeighbors x).filter (G.Adj v.val)).card
  have hr (v : WhiteArmRecipients start black) : lower v ≤ trace v ∧ trace v ≤ 4 - incident v := by
    have hu := whiteArm_profile_range old x v.val (hDegree v.val)
    rw [singleton_recipient_zero old black x J hJ hs v, Nat.zero_add] at hu
    exact hu
  have hcut (v : WhiteArmRecipients start black) : trace v + Fintype.card {a : ↥done // near a v} ≤ 4 := by
    rw [whiteArmIncidence_arrival_card]
    exact whiteArm_trace_cap old x done (hDone.trans hJ) v.val (hDegree v.val)
  have hx' (v : WhiteArmRecipients start black) (hv : extra v.val = true) :
      1 + (trace v + Fintype.card {a : ↥done // near a v}) ≤ 4 := by
    rw [whiteArmIncidence_arrival_card]
    exact singleton_extra_cap old black x J hJ done hDone b hb hNotDone v (he _ hv) (hDegree _)
  have ht := sum_whiteSingletonScalar_le_sub_empty near trace lower incident (fun v ↦ extra v.val)
    (fun v ↦ (hr v).1) (fun v ↦ (hr v).1.trans (hr v).2) hcut hx' useFar
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦
    singleton_actual_choice old black hColor x hx J hJ done hBlack hs extra z _ (histories z))) ?_
  refine ht.trans_eq (congrArg₂ (· - ·) (Finset.prod_congr rfl ?_) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)))
  · intro v _
    rw [whiteArmIncidence_arrival_card, singleton_recipient_zero old black x J hJ hs v]
    exact recipientScalarFactor_zero_trace _ _ _ _ _ _ _
  · intro a _
    rw [whiteArmIncidence_fresh_card start black done hColor a (hBlack a.val a.property)]
  · intro v _
    rw [whiteArmIncidence_arrival_card]

/-- Only the last arm of a singleton has an exceptional scalar prefix. -/
def skipWhiteEmpty (old : Cut G) (x : V) (J done : Finset V) (b : V) : Bool :=
  decide (spectators old x = ∅ ∧ J \ done = {b})

def whiteScalarChoices (start : Cut G) (black : V → Bool) (done : Finset V) (skip : Bool) :
    Finset (ArmChoices (whiteArmIncidence start black done)) :=
  if skip then Finset.univ.erase (fun _ ↦ ∅) else Finset.univ

def whiteScalarPrice (old start : Cut G) (black : V → Bool) (x : V)
    (done : Finset V) (extra : V → Bool) (useFar skip : Bool) : ℚ :=
  let full := whiteScalarFactors old start black x done extra useFar
  if skip then full - whiteScalarOmitted old start black x done extra else full

theorem whiteScalarChoices_bound (old : Cut G) (black : V → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) (done : Finset V)
    (hDone : done ⊆ J) (hBlack : ∀ b ∈ done, black b = true) (hDegree : ∀ v, G.degree v ≤ 4)
    (b : V) (hb : b ∈ J) (hNotDone : b ∉ done)
    (extra : V → Bool) (he : ∀ v, extra v = true → v ∈ (old.eraseRoot x J hJ true).freshNeighbors b)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice)) (useFar : Bool)
    (skip : Bool) (hskip : skip = true → spectators old x = ∅) :
    let start := old.eraseRoot x J hJ true
    (∑ choice ∈ whiteScalarChoices start black done skip,
      (∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)) *
        ∏ v : WhiteArmRecipients start black,
          (beta false ((final choice).profile v.val).1 ((final choice).profile v.val).2 /
            endpointWeight false (old.profile v.val).1 (old.profile v.val).2) *
            if extra v.val then endpointWeight false 1
              ((old.profile v.val).1 + (old.profile v.val).2 + (done.filter (G.Adj v.val)).card) else 1) ≤
      whiteScalarPrice old start black x done extra useFar skip := by
  cases skip
  · exact sum_whiteArmScalar_le_factors old black hColor x hx J hJ done hDone hBlack hDegree
      extra final histories useFar
  · exact singleton_actual_sum old black hColor x hx J hJ done hDone hBlack hDegree b hb hNotDone
      extra he final histories useFar (hskip rfl)

/-- Prove that the removed summand really vanishes on its original cut,
before any upper bounds are applied to the other choices. -/
theorem whiteScalarChoices_sum_eq (old : Cut G) (black : V → Bool) (x : V)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (done : Finset V) (b : V) (hi : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice))
    (f : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → ℝ)
    (prune : Bool) (hz : ∀ z, prune = true → spectators (final z) b = ∅ → f z = 0) :
    (∑ z, f z) = ∑ z ∈ whiteScalarChoices (old.eraseRoot x J hJ true) black done
      (prune && skipWhiteEmpty old x J done b), f z := by
  unfold whiteScalarChoices
  split
  · rename_i h
    obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hold, hlast⟩ := of_decide_eq_true hs
    let empty : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) := fun _ ↦ ∅
    have he : spectators (final empty) b = ∅ := by
      refine (old.whiteSingleton_armHistory_spectators_empty_iff x hold hJ
        (histories empty) hi b hlast).mpr ?_
      intro a ha
      simp [whiteArmInputFinsets, ha, empty]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ empty), hz empty hp he, sub_zero]
  · rfl

end PEPSProofs.CheckerboardWhiteGeneration

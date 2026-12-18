import PEPSProofs.CheckerboardStarWhiteArmHistory
import PEPSProofs.CheckerboardWhiteGenerationArrivalSum

/-! Identify the finite arm/arrival choices with the legs of the actual
cuts in the white-generation deletion history. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- The live white sites immediately after the white root is deleted. -/
abbrev WhiteArmRecipients (start : Cut G) (black : X → Bool) :=
  {v : X // black v = false ∧ v ∉ start.removed}

/-- A retained input from an arm arrives at its adjacent live white site. -/
abbrev whiteArmIncidence (start : Cut G) (black : X → Bool) (done : Finset X)
    (a : ↥done) (v : WhiteArmRecipients start black) : Prop :=
  G.Adj v.val a.val

/-- Forget the finite-coordinate subtypes when constructing an actual
cut deletion. Unprocessed arms need no input choices. -/
def whiteArmInputFinsets (start : Cut G) (black : X → Bool) (done : Finset X)
    (choice : ArmChoices (whiteArmIncidence start black done)) (b : X) : Finset X :=
  if hb : b ∈ done then (choice ⟨b, hb⟩).image fun v => v.val.val else ∅

theorem whiteArmInputFinsets_subset (start : Cut G) (black : X → Bool) (done : Finset X)
    (choice : ArmChoices (whiteArmIncidence start black done)) (a : ↥done) :
    whiteArmInputFinsets start black done choice a.val ⊆ start.freshNeighbors a.val := by
  rw [whiteArmInputFinsets, dite_eq_left a.property]
  intro v hv
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a.val v.val.val).mpr v.property.symm, v.val.property.2⟩

omit [Fintype X] [DecidableRel G.Adj] in
theorem whiteArmInputFinsets_card (start : Cut G) (black : X → Bool) (done : Finset X)
    (choice : ArmChoices (whiteArmIncidence start black done)) (a : ↥done) :
    (whiteArmInputFinsets start black done choice a.val).card = (choice a).card := by
  rw [whiteArmInputFinsets, dite_eq_left a.property]
  exact Finset.card_image_of_injective _ (Subtype.val_injective.comp Subtype.val_injective)

/-- Every fresh neighbor of a black arm occurs in the live white
coordinate set. In particular the input divisor uses the original
number of fresh neighbors. -/
theorem whiteArmIncidence_fresh_card (start : Cut G) (black : X → Bool) (done : Finset X)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (a : ↥done) (ha : black a.val = true) :
    Fintype.card {v : WhiteArmRecipients start black // whiteArmIncidence start black done a v} =
      (start.freshNeighbors a.val).card := by
  let e : {v : WhiteArmRecipients start black // whiteArmIncidence start black done a v} ≃
      ↥(start.freshNeighbors a.val) := {
    toFun := fun v => ⟨v.val.val, Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset a.val v.val.val).mpr v.property.symm, v.val.property.2⟩⟩
    invFun := fun v =>
      have hAdj := (G.mem_neighborFinset a.val v.val).mp (Finset.mem_sdiff.mp v.property).1
      have hWhite : black v.val = false := by
        cases h : black v.val
        · rfl
        · exact (hColor hAdj (ha.trans h.symm)).elim
      ⟨⟨v.val, hWhite, (Finset.mem_sdiff.mp v.property).2⟩, hAdj.symm⟩
    left_inv := by intro v; ext; rfl
    right_inv := by intro v; rfl
  }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

omit [Fintype X] [DecidableEq X] in
theorem whiteArmIncidence_arrival_card (start : Cut G) (black : X → Bool) (done : Finset X)
    (v : WhiteArmRecipients start black) :
    Fintype.card {a : ↥done // whiteArmIncidence start black done a v} =
      (done.filter (G.Adj v.val)).card := by
  let e : {a : ↥done // whiteArmIncidence start black done a v} ≃ ↥(done.filter (G.Adj v.val)) := {
    toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
    invFun := fun a => ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩, (Finset.mem_filter.mp a.property).2⟩
    left_inv := by intro a; rfl
    right_inv := by intro a; rfl
  }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem whiteArmIncidence_retained_card (start : Cut G) (black : X → Bool) (done : Finset X)
    (choice : ArmChoices (whiteArmIncidence start black done)) (v : WhiteArmRecipients start black) :
    (armArrivalEquiv (whiteArmIncidence start black done) choice v).card =
      (done.filter fun b => v.val ∈ whiteArmInputFinsets start black done choice b).card := by
  let f (a : {a : ↥done // whiteArmIncidence start black done a v}) : X := a.val.val
  have hImage : (armArrivalEquiv (whiteArmIncidence start black done) choice v).image f =
      done.filter fun b => v.val ∈ whiteArmInputFinsets start black done choice b := by
    ext b
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a.val.property, ?_⟩
      rw [whiteArmInputFinsets, dite_eq_left a.val.property]
      exact Finset.mem_image.mpr ⟨⟨v, a.property⟩, (mem_armArrivalEquiv _ _ _ _).mp ha, rfl⟩
    · rintro ⟨hb, hv⟩
      rw [whiteArmInputFinsets, dite_eq_left hb] at hv
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hv
      have hEq : w.val = v := Subtype.ext heq
      have hAdj : G.Adj v.val b := hEq ▸ w.property
      refine ⟨⟨⟨b, hb⟩, hAdj⟩, (mem_armArrivalEquiv _ _ _ _).mpr ?_, rfl⟩
      rwa [show (⟨v, hAdj⟩ : {w : WhiteArmRecipients start black // G.Adj w.val b}) = w from
        Subtype.ext hEq.symm]
  rw [← hImage]
  exact (Finset.card_image_of_injective _ (show Function.Injective f from
    Subtype.val_injective.comp Subtype.val_injective)).symm

/-- The old cut legs at a white site include its deleted axial
neighbors. Its possible new legs come from distinct fresh arms. -/
theorem whiteArm_profile_range (old : Cut G) (x v : X) (hv : G.degree v ≤ 4) :
    ((old.cutNeighbors x).filter (G.Adj v)).card ≤ (old.profile v).1 + (old.profile v).2 ∧
      (old.profile v).1 + (old.profile v).2 ≤ 4 - ((old.freshNeighbors x).filter (G.Adj v)).card := by
  have hCut : (old.cutNeighbors x).filter (G.Adj v) ⊆ old.cutNeighbors v := by
    intro b hb
    obtain ⟨hOld, hAdj⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v b).mpr hAdj, (Finset.mem_inter.mp hOld).2⟩
  have hFresh : (old.freshNeighbors x).filter (G.Adj v) ⊆ old.freshNeighbors v := by
    intro b hb
    obtain ⟨hOld, hAdj⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v b).mpr hAdj, (Finset.mem_sdiff.mp hOld).2⟩
  refine ⟨by simpa only [old.profile_sum] using Finset.card_le_card hCut, ?_⟩
  have hCount := Finset.card_le_card hFresh
  have hTotal := old.profile_fresh_sum v
  omega

/-- The physical profiles in actual cuts after an arbitrary prefix of
white-generation arm deletions are precisely the binomial profiles. -/
theorem whiteArmTerminal_profile (old : Cut G) (black : X → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (done : Finset X)
    (choice : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done)) {c : Cut G}
    (history : Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
      (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done c)
    (hBlack : ∀ b ∈ done, black b = true)
    (v : WhiteArmRecipients (old.eraseRoot x J hJ true) black) :
    let near := whiteArmIncidence (old.eraseRoot x J hJ true) black done
    let j := (armArrivalEquiv near choice v).card
    let d := Fintype.card {a : ↥done // near a v}
    c.profile v.val = ((old.profile v.val).1 + j, (old.profile v.val).2 + (d - j)) := by
  have hLive : v.val ∉ c.removed := by
    rw [history.removed_eq, Finset.mem_union]
    exact fun hv => hv.elim v.property.2 fun hv =>
      Bool.false_ne_true (v.property.1.symm.trans (hBlack v.val hv))
  simp only [whiteArmIncidence_arrival_card, whiteArmIncidence_retained_card]
  exact Cut.whiteRoot_matrix_armHistory_profile old black hColor x hx J hJ history v.val v.property.1 hLive

/-- Sum the costs of realized arm-deletion prefixes with their actual
input divisors. Each recipient contributes the binomial factor of its
initial profile and the number of incident processed arms. -/
theorem sum_whiteArmTerminalProfiles_eq_prod (old : Cut G) (black : X → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (done : Finset X)
    (hBlack : ∀ b ∈ done, black b = true)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice))
    (g : X → ℕ → ℕ → ℚ) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    (∑ choice : ArmChoices near,
      (∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)) *
        ∏ v : WhiteArmRecipients start black, g v.val
          ((final choice).profile v.val).1 ((final choice).profile v.val).2) =
      ∏ v : WhiteArmRecipients start black,
        let d := (done.filter (G.Adj v.val)).card
        ∑ j ∈ Finset.range (d + 1), (d.choose j : ℚ) / (6 : ℚ) ^ (d - j) *
          g v.val ((old.profile v.val).1 + j) ((old.profile v.val).2 + (d - j)) := by
  let start := old.eraseRoot x J hJ true
  let near := whiteArmIncidence start black done
  calc
    _ = ∑ choice : ArmChoices near,
        (∏ a, 1 / (6 : ℚ) ^ (Fintype.card {v : WhiteArmRecipients start black // near a v} -
          (choice a).card)) *
        ∏ v : WhiteArmRecipients start black,
          g v.val ((old.profile v.val).1 + (armArrivalEquiv near choice v).card)
            ((old.profile v.val).2 +
              (Fintype.card {a : ↥done // near a v} - (armArrivalEquiv near choice v).card)) := by
      refine Finset.sum_congr rfl fun choice _ => congrArg₂ (· * ·) ?_ ?_
      · apply Finset.prod_congr rfl
        intro a _
        rw [whiteArmIncidence_fresh_card start black done hColor a (hBlack a.val a.property),
          whiteArmInputFinsets_card]
      · apply Finset.prod_congr rfl
        intro v _
        rw [whiteArmTerminal_profile old black hColor x hx J hJ done choice (histories choice) hBlack v]
    _ = _ := by
      simpa only [near, whiteArmIncidence_arrival_card] using
        sum_armChoices_profile_eq_prod near (fun v => (old.profile v.val).1)
          (fun v => (old.profile v.val).2) (fun v => g v.val)

end PEPSProofs.CheckerboardWhiteGeneration

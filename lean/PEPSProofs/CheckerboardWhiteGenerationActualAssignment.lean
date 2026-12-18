import PEPSProofs.CheckerboardWhiteGenerationActualArrival

/-! Retained inputs in the original graph and in the recipient
coordinates are the same independent arm assignments. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- Enumerate the inputs at each arm in receiver coordinates, then
forget those coordinates to recover the original fresh-neighbor sets. -/
noncomputable def whiteArmAssignmentsEquiv (start : Cut G) (black : X → Bool) (done : Finset X)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (hBlack : ∀ b ∈ done, black b = true) :
    ArmChoices (whiteArmIncidence start black done) ≃
      ((b : ↥done) → ↥(start.freshNeighbors b.val).powerset) := by
  let encode (choice : ArmChoices (whiteArmIncidence start black done)) (b : ↥done) :
      ↥(start.freshNeighbors b.val).powerset :=
    ⟨whiteArmInputFinsets start black done choice b.val,
      Finset.mem_powerset.mpr (whiteArmInputFinsets_subset start black done choice b)⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro p q h
    funext b
    have hb := congrArg Subtype.val (congrFun h b)
    change whiteArmInputFinsets start black done p b.val = whiteArmInputFinsets start black done q b.val at hb
    rw [whiteArmInputFinsets, whiteArmInputFinsets, dite_eq_left b.property, dite_eq_left b.property] at hb
    exact Finset.image_injective (Subtype.val_injective.comp Subtype.val_injective) hb
  · intro inputs
    let choice : ArmChoices (whiteArmIncidence start black done) := fun b =>
      Finset.univ.filter fun v => v.val.val ∈ (inputs b).val
    refine ⟨choice, funext fun b => Subtype.ext ?_⟩
    change whiteArmInputFinsets start black done choice b.val = (inputs b).val
    rw [whiteArmInputFinsets, dite_eq_left b.property]
    ext v
    constructor
    · intro hv
      obtain ⟨source, hSource, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hSource).2
    · intro hv
      have hFresh := Finset.mem_sdiff.mp (Finset.mem_powerset.mp (inputs b).property hv)
      have hAdj := (G.mem_neighborFinset b.val v).mp hFresh.1
      have hWhite : black v = false := by
        cases hvColor : black v
        · rfl
        · exact (hColor hAdj ((hBlack b.val b.property).trans hvColor.symm)).elim
      let source : {v : WhiteArmRecipients start black // whiteArmIncidence start black done b v} :=
        ⟨⟨v, hWhite, hFresh.2⟩, hAdj.symm⟩
      exact Finset.mem_image.mpr ⟨source, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

@[simp]
theorem whiteArmAssignmentsEquiv_apply_val (start : Cut G) (black : X → Bool) (done : Finset X)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (hBlack : ∀ b ∈ done, black b = true)
    (choice : ArmChoices (whiteArmIncidence start black done)) (b : ↥done) :
    (whiteArmAssignmentsEquiv start black done hColor hBlack choice b).val =
      whiteArmInputFinsets start black done choice b.val := rfl

end PEPSProofs.CheckerboardWhiteGeneration

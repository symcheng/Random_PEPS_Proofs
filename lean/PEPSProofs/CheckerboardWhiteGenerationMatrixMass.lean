import PEPSProofs.CheckerboardWhiteGenerationPathSum
import PEPSProofs.CheckerboardWhiteGenerationMatrixStop

/-! The matrix mass of the actual white-generation continuation tree is
bounded by the old white spectator product and the certified factors. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive ReadoutBorn

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- Complete the scheduled matrix continuation and bound an arbitrary
endpoint function by the full terminal products. The scalar contributions are
not charged to this matrix mass. -/
theorem prefixMass_le_whiteArm_full_factors (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b)
    (x : X) (hx : black x = false) (J : Finset X) (hJ : J ⊆ old.freshNeighbors x)
    (hDegree : ∀ v, G.degree v ≤ 4)
    (hSelected : J ⊆ (old.eraseRoot x J hJ true).selected.image Prod.fst)
    (hIndependent : ∀ v ∈ J, ∀ u ∈ J, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation (old.eraseRoot x J hJ true) J (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation (old.eraseRoot x J hJ true) J 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s)
    (f : ArmContinuation (old.eraseRoot x J hJ true) J 0 → ℝ)
    (hStop : ∀ s, f s ≤ (whiteArmFullStop s.cut black : ℝ))
    (initial : ArmContinuation (old.eraseRoot x J hJ true) J (0 + J.card)) (hInitial : initial.done = ∅) :
    let start := old.eraseRoot x J hJ true
    let r := ArmContinuation.tree start J hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
    r.prefixMass 0 J.card initial f ≤
      (∏ b ∈ J, matrix b) *
        ((∏ v : WhiteArmRecipients start black,
          (endpointWeight false (old.profile v.val).1 (old.profile v.val).2 : ℝ)) *
            ∏ v : WhiteArmRecipients start black,
              (matrixFactor (decide (0 < (old.profile v.val).1))
                ((old.cutNeighbors x).filter (G.Adj v.val)).card
                ((old.freshNeighbors x).filter (G.Adj v.val)).card
                (J.filter (G.Adj v.val)).card : ℝ)) := by
  intro start r
  have hBlack (b : X) (hb : b ∈ J) : black b = true := by
    have he : (b, x) ∈ start.blackSelected black := by
      rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ true]
      exact Finset.mem_image_of_mem _ hb
    exact (Cut.mem_blackSelected.mp he).2
  let e := ArmContinuation.prefixInputsEquiv start J hSelected hIndependent pick matrix hMatrix
    scalar hScalar terminal hTerminal 0 J.card initial
  let path : r.Prefix 0 J.card initial :=
    e.symm fun _ => ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hDone : ArmContinuation.scheduledDone J pick J.card initial.done = J :=
    (ArmContinuation.tree_prefix_done start J hSelected hIndependent pick matrix hMatrix
      scalar hScalar terminal hTerminal 0 J.card initial path).symm.trans
        (r.prefixEndpoint 0 J.card initial path).done_eq_of_zero
  have hPrefixDone : ArmContinuation.scheduledDone J pick J.card initial.done \ initial.done = J := by
    rw [hDone, hInitial, Finset.sdiff_empty]
  have hPaths := ArmContinuation.prefixMass_eq_sum_whiteArmChoices start J hSelected hIndependent pick
    matrix hMatrix scalar hScalar terminal hTerminal black hColor hBlack 0 J.card initial hInitial
  dsimp only at hPaths
  rw [hPrefixDone] at hPaths
  obtain ⟨final, hHistory, hMass⟩ := hPaths
  rw [hMass f]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun b _ => hMatrix b)
  calc
    _ ≤ ∑ choice : ArmChoices (whiteArmIncidence start black J),
        (∏ b : ↥J, 1 / (6 : ℝ) ^ ((start.freshNeighbors b.val).card -
          (whiteArmInputFinsets start black J choice b.val).card)) *
              (whiteArmFullStop (final choice).cut black : ℝ) :=
      Finset.sum_le_sum fun choice _ =>
        mul_le_mul_of_nonneg_left (hStop (final choice)) (Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by
      have hRat := sum_whiteArmFullStop_le_factors old black hWhite hColor x hx J hJ hDegree
        (fun choice => (final choice).cut) (fun choice => (hHistory choice).2)
      dsimp only at hRat
      have hReal := (Rat.cast_le (K := ℝ)).mpr hRat
      push_cast at hReal
      exact hReal

theorem matrixMass_le_whiteArm_factors (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b)
    (x : X) (hx : black x = false) (J : Finset X) (hJ : J ⊆ old.freshNeighbors x)
    (hDegree : ∀ v, G.degree v ≤ 4)
    (hSelected : J ⊆ (old.eraseRoot x J hJ true).selected.image Prod.fst)
    (hIndependent : ∀ v ∈ J, ∀ u ∈ J, ¬ G.Adj v u)
    (pick : ∀ r : Finset X, r.Nonempty → ↥r)
    (matrix : X → ℝ) (hMatrix : ∀ b, 0 ≤ matrix b)
    (scalar : ∀ n, ArmContinuation (old.eraseRoot x J hJ true) J (n + 1) → ℝ)
    (hScalar : ∀ n s, 0 ≤ scalar n s)
    (terminal : ArmContinuation (old.eraseRoot x J hJ true) J 0 → ℝ)
    (hTerminal : ∀ s, 0 ≤ terminal s)
    (hStop : ∀ s, terminal s ≤ (CheckerboardStar.generalStopPrice s.cut black : ℝ))
    (initial : ArmContinuation (old.eraseRoot x J hJ true) J (0 + J.card)) (hInitial : initial.done = ∅) :
    let start := old.eraseRoot x J hJ true
    let r := ArmContinuation.tree start J hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal
    r.matrixMass (0 + J.card) initial ≤
      (∏ b ∈ J, matrix b) *
        ((∏ v : WhiteArmRecipients start black,
          (endpointWeight false (old.profile v.val).1 (old.profile v.val).2 : ℝ)) *
            ∏ v : WhiteArmRecipients start black,
              (matrixFactor (decide (0 < (old.profile v.val).1))
                ((old.cutNeighbors x).filter (G.Adj v.val)).card
                ((old.freshNeighbors x).filter (G.Adj v.val)).card
                (J.filter (G.Adj v.val)).card : ℝ)) := by
  intro start r
  rw [BlackArmTree.matrixMass_eq_prefixMass]
  refine prefixMass_le_whiteArm_full_factors old black hWhite hColor x hx J hJ hDegree
    hSelected hIndependent pick matrix hMatrix scalar hScalar terminal hTerminal terminal ?_ initial hInitial
  intro s
  refine (hStop s).trans (Rat.cast_le.mpr ?_)
  exact le_add_of_nonneg_right (by split <;> norm_num)

end PEPSProofs.CheckerboardWhiteGeneration

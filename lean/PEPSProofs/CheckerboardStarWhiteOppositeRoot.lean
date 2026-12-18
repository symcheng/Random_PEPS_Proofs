import PEPSProofs.CheckerboardStarPlanarWitness

/-! The root and two terminal nodes of the white opposite-spoke numeric
witness. The remaining descendant bounds of the root belong to the larger
certificate. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

private def whiteOppositeStart : PlanarCutSummary :=
  PlanarCutSummary.ofEdges {0} (starRepresentativeEdges 1)

private def whiteOppositeMotion : StarPlaneMotion := ⟨true, false, false, (1, 1)⟩

def whiteOppositeRoot : PlanarCutSummary := ⟨{(1, 1)}, {(1, 0), (1, 2)}⟩

def whiteOppositeFirstMatrixChild : PlanarCutSummary := ⟨{(1, 0), (1, 1)}, {(1, 2)}⟩

private def gridBlack : StarPoint → Bool := starPlanarBlack true

private def whiteOppositeSubsetIndex (J : Finset StarPoint) : ℕ :=
  (if (2, 0) ∈ J then 1 else 0) + (if (0, 0) ∈ J then 2 else 0) +
    (if (1, -1) ∈ J then 4 else 0)

def whiteOppositeRootMatrixPrices (J : Finset StarPoint) : ℕ :=
  (#[565856218, 398524463, 249352776, 121600950, 459835704, 226387254, 226387254, 153678131] : Array ℕ).getD
    (whiteOppositeSubsetIndex J) 0

def whiteOppositeRootScalarPrices (J : Finset StarPoint) : ℕ :=
  (#[0, 186099558, 186099558, 222415752, 186099558, 482452229, 482452229, 278891121] : Array ℕ).getD
    (whiteOppositeSubsetIndex J) 0

theorem whiteOppositeRoot_normalized :
    whiteOppositeMotion.PreservesColor ∧ whiteOppositeStart.map whiteOppositeMotion = whiteOppositeRoot := by
  constructor <;> decide +kernel

theorem whiteOppositeFirstMatrixChild_eq :
    (whiteOppositeRoot.eraseRoot (1, 0) ∅ true).trim = whiteOppositeFirstMatrixChild := by
  decide +kernel

/-- The first child deletes its only endpoint using the signed row. Its
matrix children are precisely scalar-free star restarts. -/
theorem whiteOppositeFirstMatrixChild_charge :
    whiteOppositeFirstMatrixChild.ValidDeletion gridBlack (1, 2) .signed ∧
      (whiteOppositeFirstMatrixChild.deletionRow gridBlack (1, 2) .signed
        (planarRestartUpper true) (fun _ ↦ 0)).chargeAt 99999 100000 = whiteOppositeRootMatrixPrices ∅ := by
  decide +kernel

/-- The exact root charge for the recorded subset bounds. The bounds for
the children are the inputs to this identity. -/
theorem whiteOppositeRoot_charge :
    whiteOppositeRoot.ValidDeletion gridBlack (1, 0) .mixed ∧
      (whiteOppositeRoot.deletionRow gridBlack (1, 0) .mixed whiteOppositeRootMatrixPrices
        whiteOppositeRootScalarPrices).chargeAt 99999 100000 = 298805490 := by
  decide +kernel

private def whiteOppositeFirstNode : PlanarWitnessNode :=
  ⟨⟨whiteOppositeFirstMatrixChild, 565856218, 1, 2⟩, (1,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,2)}, .starRestart, .starRestart⟩,
    ⟨{(0,2)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2)}, .starRestart, .starRestart⟩,
    ⟨{(1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2), (1,3)}, .starRestart, .starRestart⟩
  ]⟩

private def whiteOppositeEmptyLookup : ℕ → Option PlanarWitnessHeader := fun _ ↦ none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem whiteOppositeFirstNode_checked : whiteOppositeFirstNode.check (starPlanarBlack true) whiteOppositeEmptyLookup = true := by
  decide +kernel

private def whiteOppositeRootInputs : List PlanarWitnessInputs := [
    ⟨∅, .reference 1 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,0)}, .reference 2455 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,0)}, .reference 15216 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .reference 26417 ⟨true, false, false, (0,0)⟩, .reference 29833 ⟨true, false, false, (0,0)⟩⟩,
    ⟨{(1,-1)}, .reference 20331 ⟨false, false, false, (-1,1)⟩, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .reference 32635 ⟨false, false, false, (-1,1)⟩, .reference 34077 ⟨false, false, true, (-1,1)⟩⟩,
    ⟨{(0,0), (1,-1)}, .reference 32635 ⟨false, true, false, (1,1)⟩, .reference 34077 ⟨false, true, true, (1,1)⟩⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .reference 36050 ⟨true, true, false, (2,0)⟩, .reference 36588 ⟨true, true, false, (2,0)⟩⟩
]

def whiteOppositeRootNode : PlanarWitnessNode :=
  ⟨⟨whiteOppositeRoot, 298805490, 7, 2⟩, (1, 0), .mixed, whiteOppositeRootInputs⟩

def whiteOppositeChildHeaders : ℕ → Option PlanarWitnessHeader := fun i ↦
  if i == 1 then some ⟨⟨{(1,0), (1,1)}, ↑([(1,2)] : List StarPoint)⟩, 565856218, 1, 2⟩ else
  if i == 2455 then some ⟨⟨{(0,1), (1,1)}, ↑([(0,0), (2,1)] : List StarPoint)⟩, 398524463, 5, 2⟩ else
  if i == 15216 then some ⟨⟨{(0,1), (1,1)}, ↑([(0,0), (2,1)] : List StarPoint)⟩, 249352776, 6, 2⟩ else
  if i == 20331 then some ⟨⟨{(0,1), (0,2)}, ↑([(0,0), (0,3)] : List StarPoint)⟩, 459835704, 6, 2⟩ else
  if i == 26417 then some ⟨⟨{(0,1), (1,1)}, ↑([(0,0), (0,2), (2,1)] : List StarPoint)⟩, 121600950, 6, 2⟩ else
  if i == 29833 then some ⟨⟨{(0,1), (1,1)}, ↑([(0,0), (0,2)] : List StarPoint)⟩, 222415752, 6, 1⟩ else
  if i == 32635 then some ⟨⟨{(0,1), (0,2)}, ↑([(0,0), (0,3), (1,1)] : List StarPoint)⟩, 226387254, 6, 2⟩ else
  if i == 34077 then some ⟨⟨{(0,0), (0,1)}, ↑([(0,2), (1,1)] : List StarPoint)⟩, 482452229, 6, 1⟩ else
  if i == 36050 then some ⟨⟨{(1,1), (2,1)}, ↑([(0,1), (2,0), (2,2), (3,1)] : List StarPoint)⟩, 153678131, 6, 2⟩ else
  if i == 36588 then some ⟨⟨{(1,1), (2,1)}, ↑([(2,0), (2,2), (3,1)] : List StarPoint)⟩, 278891121, 6, 1⟩ else
  none

private theorem whiteOpposite_child_0 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders ∅ true (.reference 1 ⟨false, false, false, (0,0)⟩) = some 565856218 := by
  decide +kernel

private theorem whiteOpposite_child_1 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders ∅ false (.starRestart) = some 0 := by
  decide +kernel

private theorem whiteOpposite_child_2 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0)} true (.reference 2455 ⟨true, false, true, (0,2)⟩) = some 398524463 := by
  decide +kernel

private theorem whiteOpposite_child_3 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0)} false (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_child_4 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(0,0)} true (.reference 15216 ⟨true, false, false, (0,0)⟩) = some 249352776 := by
  decide +kernel

private theorem whiteOpposite_child_5 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(0,0)} false (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_child_6 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (0,0)} true (.reference 26417 ⟨true, false, false, (0,0)⟩) = some 121600950 := by
  decide +kernel

private theorem whiteOpposite_child_7 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (0,0)} false (.reference 29833 ⟨true, false, false, (0,0)⟩) = some 222415752 := by
  decide +kernel

private theorem whiteOpposite_child_8 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(1,-1)} true (.reference 20331 ⟨false, false, false, (-1,1)⟩) = some 459835704 := by
  decide +kernel

private theorem whiteOpposite_child_9 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(1,-1)} false (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_child_10 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (1,-1)} true (.reference 32635 ⟨false, false, false, (-1,1)⟩) = some 226387254 := by
  decide +kernel

private theorem whiteOpposite_child_11 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (1,-1)} false (.reference 34077 ⟨false, false, true, (-1,1)⟩) = some 482452229 := by
  decide +kernel

private theorem whiteOpposite_child_12 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(0,0), (1,-1)} true (.reference 32635 ⟨false, true, false, (1,1)⟩) = some 226387254 := by
  decide +kernel

private theorem whiteOpposite_child_13 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(0,0), (1,-1)} false (.reference 34077 ⟨false, true, true, (1,1)⟩) = some 482452229 := by
  decide +kernel

private theorem whiteOpposite_child_14 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (0,0), (1,-1)} true (.reference 36050 ⟨true, true, false, (2,0)⟩) = some 153678131 := by
  decide +kernel

private theorem whiteOpposite_child_15 :
    whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders {(2,0), (0,0), (1,-1)} false (.reference 36588 ⟨true, true, false, (2,0)⟩) = some 278891121 := by
  decide +kernel


private def whiteOppositeCheckedPrices : List (Finset StarPoint × ℕ × ℕ) := [
    (∅, 565856218, 0),
    ({(2,0)}, 398524463, 186099558),
    ({(0,0)}, 249352776, 186099558),
    ({(2,0), (0,0)}, 121600950, 222415752),
    ({(1,-1)}, 459835704, 186099558),
    ({(2,0), (1,-1)}, 226387254, 482452229),
    ({(0,0), (1,-1)}, 226387254, 482452229),
    ({(2,0), (0,0), (1,-1)}, 153678131, 278891121)
  ]

private theorem whiteOppositeRoot_input_data :
    whiteOppositeRootNode.checkInputs gridBlack whiteOppositeChildHeaders = some whiteOppositeCheckedPrices := by
  unfold PlanarWitnessNode.checkInputs
  have hKind : whiteOppositeRootNode.deletion = PlanarDeletionKind.mixed := rfl
  simp only [hKind, ite_true]
  change whiteOppositeRootInputs.mapM (fun input ↦ do
    let m ← whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders input.subset true input.matrix
    let u ← whiteOppositeRootNode.checkChild gridBlack whiteOppositeChildHeaders input.subset false input.scalar
    pure (input.subset, m, u)) = some whiteOppositeCheckedPrices
  simp only [whiteOppositeRootInputs, List.mapM_cons, List.mapM_nil, Option.pure_def,
    whiteOpposite_child_0, whiteOpposite_child_1, whiteOpposite_child_2, whiteOpposite_child_3,
    whiteOpposite_child_4, whiteOpposite_child_5, whiteOpposite_child_6, whiteOpposite_child_7,
    whiteOpposite_child_8, whiteOpposite_child_9, whiteOpposite_child_10, whiteOpposite_child_11,
    whiteOpposite_child_12, whiteOpposite_child_13, whiteOpposite_child_14, whiteOpposite_child_15,
    whiteOppositeCheckedPrices]
  rfl

/-- Every immediate root reference matches the actual child summary.
The arithmetic uses the bounds recorded in those referenced headers. -/
theorem whiteOppositeRootNode_checked :
    whiteOppositeRootNode.check gridBlack whiteOppositeChildHeaders = true := by
  exact whiteOppositeRootNode.check_of_input_data gridBlack whiteOppositeChildHeaders
    (by decide +kernel) whiteOppositeRoot_input_data (by decide +kernel)


private def whiteOppositeMixedInputs : List PlanarWitnessInputs := [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4), (2,2)}, .generalStop false, .starRestart⟩]

private def whiteOppositeMixedTerminalNode : PlanarWitnessNode := ⟨⟨⟨{(0,2), (0,3), (1,1), (1,2), (1,3)}, ↑([(0,1), (1,0), (2,3)] : List StarPoint)⟩, 259881239, 1, 2⟩, (2,3), .mixed, whiteOppositeMixedInputs⟩


private theorem whiteOpposite_mixed_child_0 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup ∅ true
      (.generalStop false) = some 746432041 := by
  let child := whiteOppositeMixedTerminalNode.child ∅ true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 746432041
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 7466411000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_1 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup ∅ false
      (.starRestart) = some 0 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_2 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3)} true
      (.generalStop false) = some 740420093 := by
  let child := whiteOppositeMixedTerminalNode.child {(3, 3)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 740420093
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 7466411000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_3 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3)} false
      (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_4 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,4)} true
      (.generalStop false) = some 740420093 := by
  let child := whiteOppositeMixedTerminalNode.child {(2, 4)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 740420093
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 7466411000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_5 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,4)} false
      (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_6 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,4)} true
      (.generalStop false) = some 736239648 := by
  let child := whiteOppositeMixedTerminalNode.child {(3, 3), (2, 4)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 736239648
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 7466411000, 8778281000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_7 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,4)} false
      (.starRestart) = some 548654508 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_8 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,2)} true
      (.generalStop false) = some 128893667 := by
  let child := whiteOppositeMixedTerminalNode.child {(2, 2)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 128893667
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 1528139000, 7466411000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_9 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,2)} false
      (.starRestart) = some 186099558 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_10 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,2)} true
      (.generalStop false) = some 128165928 := by
  let child := whiteOppositeMixedTerminalNode.child {(3, 3), (2, 2)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 128165928
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 1528139000, 7466411000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_11 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,2)} false
      (.starRestart) = some 548654508 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_12 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,4), (2,2)} true
      (.generalStop false) = some 128165928 := by
  let child := whiteOppositeMixedTerminalNode.child {(2, 4), (2, 2)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 128165928
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 1528139000, 7466411000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_13 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(2,4), (2,2)} false
      (.starRestart) = some 540178104 := by
  decide +kernel

private theorem whiteOpposite_mixed_child_14 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,4), (2,2)} true
      (.generalStop false) = some 127450076 := by
  let child := whiteOppositeMixedTerminalNode.child {(3, 3), (2, 4), (2, 2)} true
  have hCount : (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3 := by
    decide +kernel
  change (if (child.endpoints.filter fun x ↦ starPlanarBlack true x = true).card ≤ 3
      then some (child.generalUpper (starPlanarBlack true)) else none) = some 127450076
  rw [ite_eq_left hCount, PlanarCutSummary.generalUpper_of_sorted _ _ (by decide +kernel)
    [999720000, 1528139000, 7466411000, 8778281000, 8778281000] (by norm_num [List.pairwise_cons]) (by decide +kernel)]
  decide +kernel

private theorem whiteOpposite_mixed_child_15 :
    whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup {(3,3), (2,4), (2,2)} false
      (.starRestart) = some 493800241 := by
  decide +kernel

private def whiteOppositeMixedPrices : List (Finset StarPoint × ℕ × ℕ) := [
    (∅, 746432041, 0),
    ({(3,3)}, 740420093, 186099558),
    ({(2,4)}, 740420093, 186099558),
    ({(3,3), (2,4)}, 736239648, 548654508),
    ({(2,2)}, 128893667, 186099558),
    ({(3,3), (2,2)}, 128165928, 548654508),
    ({(2,4), (2,2)}, 128165928, 540178104),
    ({(3,3), (2,4), (2,2)}, 127450076, 493800241)]

private theorem whiteOppositeMixed_input_data :
    whiteOppositeMixedTerminalNode.checkInputs (starPlanarBlack true) whiteOppositeEmptyLookup = some whiteOppositeMixedPrices := by
  unfold PlanarWitnessNode.checkInputs
  have hKind : whiteOppositeMixedTerminalNode.deletion = PlanarDeletionKind.mixed := rfl
  simp only [hKind, ite_true]
  change whiteOppositeMixedInputs.mapM (fun input ↦ do
    let m ← whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup input.subset true input.matrix
    let u ← whiteOppositeMixedTerminalNode.checkChild (starPlanarBlack true) whiteOppositeEmptyLookup input.subset false input.scalar
    pure (input.subset, m, u)) = some whiteOppositeMixedPrices
  simp only [whiteOppositeMixedInputs, List.mapM_cons, List.mapM_nil, Option.pure_def, whiteOpposite_mixed_child_0, whiteOpposite_mixed_child_1, whiteOpposite_mixed_child_2, whiteOpposite_mixed_child_3, whiteOpposite_mixed_child_4, whiteOpposite_mixed_child_5, whiteOpposite_mixed_child_6, whiteOpposite_mixed_child_7, whiteOpposite_mixed_child_8, whiteOpposite_mixed_child_9, whiteOpposite_mixed_child_10, whiteOpposite_mixed_child_11, whiteOpposite_mixed_child_12, whiteOpposite_mixed_child_13, whiteOpposite_mixed_child_14, whiteOpposite_mixed_child_15, whiteOppositeMixedPrices]
  rfl

theorem whiteOppositeMixedTerminalNode_checked : whiteOppositeMixedTerminalNode.check (starPlanarBlack true) whiteOppositeEmptyLookup = true :=
  whiteOppositeMixedTerminalNode.check_of_input_data (starPlanarBlack true) whiteOppositeEmptyLookup
    (by decide +kernel) whiteOppositeMixed_input_data (by
      have hs := PlanarCutSummary.spectatorUpper_of_sorted
        whiteOppositeMixedTerminalNode.header.cut (starPlanarBlack true) whiteOppositeMixedTerminalNode.root [810341502, 4895104896] (by norm_num [List.pairwise_cons]) (by decide +kernel)
      unfold PlanarWitnessNode.chargeFromInputs
      have hk : whiteOppositeMixedTerminalNode.deletion = PlanarDeletionKind.mixed := rfl
      simp only [hk, PlanarCutSummary.deletionRow, hs]
      decide +kernel)

end PEPSProofs.ReadoutBorn.CheckerboardStar

import PEPSProofs.CheckerboardStarPlanarWitness
import PEPSProofs.CheckerboardStarPlanarPrices

/-! A successful finite check supplies a certified price for each fresh
input subset, through the same ledger row selected by the evaluator. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

private theorem option_mapM_projection {A B C : Type*} (f : A → Option B) (g : A → C) (k : B → C)
    (hg : ∀ a b, f a = some b → g a = k b) {as : List A} {bs : List B}
    (h : as.mapM f = some bs) :
    as.map g = bs.map k ∧ ∀ b ∈ bs, ∃ a ∈ as, f a = some b := by
  induction as generalizing bs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst bs
    simp
  | cons a as ih =>
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases ht : as.mapM f with
      | none => simp [ha, ht] at h
      | some tail =>
        have he : b :: tail = bs := by simpa [ha, ht] using h
        subst bs
        obtain ⟨hm, hp⟩ := ih ht
        refine ⟨by simp only [List.map_cons, hg a b ha, hm], ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨u, hu, hfu⟩ := hp c hc
          exact ⟨u, List.mem_cons_of_mem _ hu, hfu⟩

namespace PlanarWitnessNode

private def checkedInput (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (input : PlanarWitnessInputs) :
    Option (Finset StarPoint × ℕ × ℕ) := do
  let m ← node.checkChild black lookup input.subset true input.matrix
  let u ← if node.deletion = PlanarDeletionKind.mixed then
    node.checkChild black lookup input.subset false input.scalar else some 0
  pure (input.subset, m, u)

private theorem checkedInput_some (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (input : PlanarWitnessInputs)
    (item : Finset StarPoint × ℕ × ℕ) (h : node.checkedInput black lookup input = some item) :
    input.subset = item.1 ∧ node.checkChild black lookup input.subset true input.matrix = some item.2.1 ∧
      (if node.deletion = PlanarDeletionKind.mixed then
        node.checkChild black lookup input.subset false input.scalar else some 0) = some item.2.2 := by
  rw [checkedInput] at h
  obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.mp h
  have hs' : (if node.deletion = PlanarDeletionKind.mixed then
      node.checkChild black lookup input.subset false input.scalar else some 0).bind
      (fun u ↦ some (input.subset, m, u)) = some item := by
    by_cases hMix : node.deletion = PlanarDeletionKind.mixed <;> simpa [hMix] using hs
  obtain ⟨u, hu, hi⟩ := Option.bind_eq_some_iff.mp hs'
  have he : (input.subset, m, u) = item := Option.some.inj hi
  subst item
  exact ⟨rfl, hm, hu⟩

/-- A true check gives a legal root and priced children covering every
fresh subset. A mixed row checks both prices from the same input entry.
The exactly recomputed discounted row fits the header's allowance. -/
theorem check_sound (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (h : node.check black lookup = true) :
    0 < node.header.depth ∧ node.header.cut.ValidDeletion black node.root node.deletion ∧
    ∃ (matrix scalar : Finset StarPoint → ℕ),
      (∀ J ⊆ node.header.cut.fresh node.root, ∃ input ∈ node.inputs,
        input.subset = J ∧ node.checkChild black lookup J true input.matrix = some (matrix J) ∧
          (if node.deletion = PlanarDeletionKind.mixed then
            node.checkChild black lookup J false input.scalar else some 0) = some (scalar J)) ∧
      (node.header.cut.deletionRow black node.root node.deletion matrix scalar).chargeAt
        99999 100000 ≤ node.header.upper := by
  by_cases hReady : 0 < node.header.depth ∧ node.header.cut.ValidDeletion black node.root node.deletion ∧
      (node.inputs.map PlanarWitnessInputs.subset).toFinset = (node.header.cut.fresh node.root).powerset
  · unfold check at h
    dsimp only at h
    rw [ite_eq_left hReady] at h
    change (match node.inputs.mapM (node.checkedInput black lookup) with
      | none => false
      | some ledger =>
        let price (J : Finset StarPoint) := ((ledger.find? fun row ↦ row.1 == J).map Prod.snd).getD (0, 0)
        let row := node.header.cut.deletionRow black node.root node.deletion
          (fun J ↦ (price J).1) (fun J ↦ (price J).2)
        decide (row.chargeAt 99999 100000 ≤ node.header.upper)) = true at h
    cases hRun : node.inputs.mapM (node.checkedInput black lookup) with
    | none => simp [hRun] at h
    | some ledger =>
      rw [hRun] at h
      let price (J : Finset StarPoint) := ((ledger.find? fun row ↦ row.1 == J).map Prod.snd).getD (0, 0)
      have hCharge : (node.header.cut.deletionRow black node.root node.deletion
          (fun J ↦ (price J).1) (fun J ↦ (price J).2)).chargeAt 99999 100000 ≤ node.header.upper :=
        of_decide_eq_true h
      obtain ⟨hKeys, hOrigin⟩ := option_mapM_projection (node.checkedInput black lookup)
        PlanarWitnessInputs.subset Prod.fst (fun input item hs ↦ (node.checkedInput_some black lookup input item hs).1)
        hRun
      refine ⟨hReady.1, hReady.2.1, fun J ↦ (price J).1, fun J ↦ (price J).2, ?_, hCharge⟩
      intro J hJ
      have hm : J ∈ ledger.map Prod.fst := by
        rw [← hKeys, ← List.mem_toFinset, hReady.2.2]
        exact Finset.mem_powerset.mpr hJ
      have hFind : ∃ item, (ledger.find? fun row ↦ row.1 == J) = some item := by
        rw [← Option.isSome_iff_exists, List.find?_isSome]
        obtain ⟨item, hi, hk⟩ := List.mem_map.mp hm
        exact ⟨item, hi, by simp [hk]⟩
      obtain ⟨item, hi⟩ := hFind
      have hKey : item.1 = J := by simpa using List.find?_some hi
      obtain ⟨input, hInput, hValue⟩ := hOrigin item (List.mem_of_find?_eq_some hi)
      obtain ⟨hSubset, hMatrix, hScalar⟩ := node.checkedInput_some black lookup input item hValue
      have hSubset' := hSubset.trans hKey
      have hPrice : price J = item.2 := by simp [price, hi]
      refine ⟨input, hInput, hSubset', ?_, ?_⟩
      · change node.checkChild black lookup J true input.matrix = some (price J).1
        rw [hPrice, ← hSubset']
        exact hMatrix
      · change (if node.deletion = PlanarDeletionKind.mixed then
          node.checkChild black lookup J false input.scalar else some 0) = some (price J).2
        rw [hPrice, ← hSubset']
        exact hScalar
  · simp [check, hReady] at h

end PlanarWitnessNode

namespace PlanarCutSummary

/-- The compact checker's stop price agrees with the oriented-edge
checker, including the distinct black endpoint count. -/
theorem generalUpper_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (black : StarPoint → Bool) (hE : ∀ e ∈ E, e.2 ∈ starPlanarNeighbors e.1 ∧ e.2 ∈ R) :
    (ofEdges R E).generalUpper black = starPlanarGeneralStopUpper R E black := by
  simp [generalUpper, starPlanarGeneralStopUpper, starPlanarBlackCount, starPlanarWeightPrices,
    profile_ofEdges R E _ hE, Multiset.map_map]

/-- The compact checker and the oriented-edge checker sort and multiply
the same individually rounded spectator factors. -/
theorem spectatorUpper_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (black : StarPoint → Bool) (x : StarPoint)
    (hE : ∀ e ∈ E, e.2 ∈ starPlanarNeighbors e.1 ∧ e.2 ∈ R) :
    (ofEdges R E).spectatorUpper black x = starPlanarSpectatorUpper R E black x := by
  simp [spectatorUpper, spectators, starPlanarSpectatorUpper, starPlanarSpectatorPrices, profile_ofEdges R E _ hE]

end PlanarCutSummary

end PEPSProofs.ReadoutBorn.CheckerboardStar

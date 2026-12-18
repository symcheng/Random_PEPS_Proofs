import PEPSProofs.ReadoutDeletionEightPlanTail

/-! The two local steps of plaquette growth: completing the seed
square, and growing a square across a side already removed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An oriented four-cycle with distinct sites. The chosen starting
side determines the orientation of a local growth step. -/
structure ReadoutEightPlaquette (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  d : V
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  ac : a ≠ c
  bd : b ≠ d

def ReadoutEightPlaquette.sites (P : ReadoutEightPlaquette G) : Finset V := {P.a, P.b, P.c, P.d}

private theorem readoutEightEarlierDegree_two {R : Finset V} {v u w : V}
    (hu : u ∈ R) (hw : w ∈ R) (hvu : G.Adj v u) (hvw : G.Adj v w) (hne : u ≠ w) :
    2 ≤ readoutEightEarlierDegree G R v := by
  have hs : ({u, w} : Finset V) ⊆ G.neighborFinset v ∩ R := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hvu, hu⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hvw, hw⟩
  have h := Finset.card_le_card hs
  rwa [Finset.card_pair_eq_two_iff.mpr hne] at h

private theorem readoutEight_plaquetteStep_single (R : Finset V) (v : V)
    (hlo : 2 ≤ readoutEightEarlierDegree G R v) (hhi : readoutEightEarlierDegree G R v ≤ 4) :
    ∃ order : ReadoutEightCoreOrder G R {v},
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
  obtain ⟨block, hAll, hTally⟩ := readoutEight_ordinary_singleton_block R v hlo hhi
  let order := ReadoutEightCoreOrder.step block (Finset.disjoint_empty_right _) (.done (R ∪ {v}))
  have hUnion : ({v} : Finset V) ∪ ∅ = {v} := Finset.union_empty _
  -- Keep the index along with its three certified fields during the cast.
  have h : ∃ p : ReadoutEightCoreOrder G R (({v} : Finset V) ∪ ∅),
      p.allPredecessors ∧ p.tally.seedPairs = 0 ∧ p.tally.startupSingles = 0 :=
    ⟨order, ⟨hAll, trivial⟩, by simp only [order, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hTally],
      by simp only [order, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hTally]⟩
  rwa [hUnion] at h

private theorem readoutEight_plaquetteStep_pair (R : Finset V) {v w : V}
    (hAdj : G.Adj v w) (hv : v ∉ R) (hw : w ∉ R) (hDegree : ∀ u, G.degree u ≤ 4)
    (hvLo : 1 ≤ readoutEightEarlierDegree G R v) (hwLo : 1 ≤ readoutEightEarlierDegree G R w) :
    ∃ order : ReadoutEightCoreOrder G R {v, w},
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
  have hDir {v w : V} (hAdj : G.Adj v w) (hv : v ∉ R) (hw : w ∉ R)
      (hLo : 1 ≤ readoutEightEarlierDegree G R v)
      (hOrd : readoutEightEarlierDegree G R v ≤ readoutEightEarlierDegree G R w) :
      ∃ order : ReadoutEightCoreOrder G R {v, w},
        order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
    let P : ReadoutGraphDimer G := ⟨v, w, hAdj⟩
    have hD : Disjoint R P.sites := by
      apply Finset.disjoint_left.mpr
      intro u hu h
      change u ∈ ({v, w} : Finset V) at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hv hu
      · exact hw hu
    obtain ⟨block, hAll, hTally⟩ := readoutEight_ordinary_dimer_block R P hD hDegree hLo hOrd
    let order := ReadoutEightCoreOrder.step block (Finset.disjoint_empty_right _) (.done (R ∪ P.sites))
    have h : ∃ p : ReadoutEightCoreOrder G R (P.sites ∪ ∅),
        p.allPredecessors ∧ p.tally.seedPairs = 0 ∧ p.tally.startupSingles = 0 :=
      ⟨order, ⟨hAll, trivial⟩,
        by simp only [order, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hTally],
        by simp only [order, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hTally]⟩
    change (∃ p : ReadoutEightCoreOrder G R (({v, w} : Finset V) ∪ ∅),
      p.allPredecessors ∧ p.tally.seedPairs = 0 ∧ p.tally.startupSingles = 0) at h
    rwa [Finset.union_empty] at h
  rcases le_total (readoutEightEarlierDegree G R v) (readoutEightEarlierDegree G R w) with h | h
  · exact hDir hAdj hv hw hvLo h
  · have h' := hDir hAdj.symm hw hv hwLo h
    rwa [Finset.pair_comm w v] at h'

/-- Growing across a known side adds zero sites, one ordinary
singleton, or one ordinary dimer. All predecessor edges are selected. -/
theorem ReadoutEightPlaquette.grow (P : ReadoutEightPlaquette G) (R : Finset V)
    (ha : P.a ∈ R) (hb : P.b ∈ R) (hDegree : ∀ v, G.degree v ≤ 4) :
    ∃ order : ReadoutEightCoreOrder G R (P.sites \ R),
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
  by_cases hc : P.c ∈ R <;> by_cases hd : P.d ∈ R
  · have hSet : P.sites \ R = ∅ := by
      ext x
      simp only [ReadoutEightPlaquette.sites, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]
      grind
    rw [hSet]
    exact ⟨.done R, trivial, rfl, rfl⟩
  · have hSet : P.sites \ R = {P.d} := by
      ext x
      simp only [ReadoutEightPlaquette.sites, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hSet]
    have hLo := readoutEightEarlierDegree_two ha hc P.da P.cd.symm P.ac
    exact readoutEight_plaquetteStep_single R P.d hLo ((readoutEightEarlierDegree_le R P.d).trans (hDegree _))
  · have hSet : P.sites \ R = {P.c} := by
      ext x
      simp only [ReadoutEightPlaquette.sites, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hSet]
    have hLo := readoutEightEarlierDegree_two hb hd P.bc.symm P.cd P.bd
    exact readoutEight_plaquetteStep_single R P.c hLo ((readoutEightEarlierDegree_le R P.c).trans (hDegree _))
  · have hSet : P.sites \ R = {P.c, P.d} := by
      ext x
      simp only [ReadoutEightPlaquette.sites, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hSet]
    exact readoutEight_plaquetteStep_pair R P.cd hc hd hDegree
      (readoutEightEarlierDegree_pos R hb P.bc.symm) (readoutEightEarlierDegree_pos R ha P.da)

/-- The seed itself consumes two adjacent sites, then completes its
square with at most two startup singletons. -/
theorem ReadoutEightPlaquette.seed (P : ReadoutEightPlaquette G) :
    ∃ order : ReadoutEightCoreOrder G ∅ P.sites,
      order.allPredecessors ∧ order.tally.seedPairs = 1 ∧ order.tally.startupSingles = 2 := by
  let Q : ReadoutGraphDimer G := ⟨P.a, P.b, P.ab⟩
  let R := (∅ : Finset V) ∪ Q.sites
  let R' := R ∪ {P.c}
  obtain ⟨C, hC, hCL⟩ := readoutEightClosedLegs_adj R
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) P.bc.symm
  obtain ⟨D, hD, hDL⟩ := readoutEightClosedLegs_adj R'
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) P.cd.symm
  have hDisj : Disjoint ({P.c} : Finset V) ({P.d} ∪ ∅) := by
    simp [G.ne_of_adj P.cd]
  have hQ : Disjoint Q.sites (({P.c} : Finset V) ∪ ({P.d} ∪ ∅)) := by
    simp only [Q, ReadoutGraphDimer.sites, Finset.union_empty, Finset.singleton_union,
      Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro x hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact P.ac h
    · exact (G.ne_of_adj P.da).symm h
    · exact G.ne_of_adj P.bc h
    · exact P.bd h
  let p₀ := ReadoutEightCoreBlock.seed (R := (∅ : Finset V)) Q
  let p₁ := ReadoutEightCoreBlock.startup P.c C hCL (hC.ge)
  let p₂ := ReadoutEightCoreBlock.startup P.d D hDL (hD.ge)
  let order := ReadoutEightCoreOrder.step p₀ hQ
    (.step p₁ hDisj (.step p₂ (Finset.disjoint_empty_right _) (.done (R' ∪ {P.d}))))
  have h : ∃ order : ReadoutEightCoreOrder G ∅ (Q.sites ∪ ({P.c} ∪ ({P.d} ∪ ∅))),
      order.allPredecessors ∧ order.tally.seedPairs = 1 ∧ order.tally.startupSingles = 2 :=
    ⟨order, ⟨trivial, trivial, trivial, trivial⟩, rfl, rfl⟩
  have hEq : Q.sites ∪ ({P.c} ∪ ({P.d} ∪ ∅)) = P.sites := by
    ext x
    simp only [Q, ReadoutGraphDimer.sites, ReadoutEightPlaquette.sites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty]
    tauto
  rwa [hEq] at h

end PEPSProofs.ReadoutBorn

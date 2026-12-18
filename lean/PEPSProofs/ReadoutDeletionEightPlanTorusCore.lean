import PEPSProofs.ReadoutDeletionEightPlanAppend
import PEPSProofs.ReadoutDeletionEightPlanTorusPlaquette
import PEPSProofs.FiveFullTorusBridge

/-! A maximal plaquette-growth prefix covers the original connected
torus support. Complete this prefix by the verified greedy phase. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "Q" => torusGraph L L

omit [Fact (2 < L)] in
private theorem readoutEight_plaquette_maximal_covers (S R : Finset TV)
    (hConn : ((Q).induce (S : Set TV)).Connected)
    (hGrow : ∀ P : ReadoutEightPlaquette Q,
      P.sites ⊆ closedSupportNeighborhood Q S → P.a ∈ R → P.b ∈ R → P.sites ⊆ R)
    {u v : TV} (hu : u ∈ S) (hv : v ∈ S) (hUV : (Q).Adj u v) (huR : u ∈ R) (hvR : v ∈ R) :
    S ⊆ R := by
  let good (a : S) := a.val ∈ R ∧ ∃ b ∈ S, (Q).Adj a.val b ∧ b ∈ R
  intro x hx
  let a : S := ⟨u, hu⟩
  let b : S := ⟨x, hx⟩
  have hGood : good a := ⟨huR, v, hv, hUV, hvR⟩
  have hStep (s t : S) (h : ((Q).induce (S : Set TV)).Adj s t) (hs : good s) :
      good t := by
    obtain ⟨hsR, w, hw, hsw, hwR⟩ := hs
    exact ⟨readoutEight_torus_plaquette_propagate S R hGrow s.property hw t.property hsw h hsR hwR,
      s.val, s.property, h.symm, hsR⟩
  obtain ⟨p⟩ := hConn.preconnected a b
  have hWalk {s t : S} (walk : ((Q).induce (S : Set TV)).Walk s t) : good s → good t := by
    induction walk with
    | nil => exact id
    | @cons s t b h walk ih => exact fun hs ↦ ih (hStep s t h hs)
  exact (hWalk p hGood).1

/-- Keep the chosen square outside the ordinary growth order. This lets
the two denominators use different integrations on that square. -/
theorem readoutEight_torus_after_square (S : Finset TV)
    (hConn : ((Q).induce (S : Set TV)).Connected) (P : ReadoutEightPlaquette Q)
    (hu : P.a ∈ S) (hv : P.b ∈ S) :
    ∃ (A : Finset TV) (order : ReadoutEightCoreOrder Q P.sites A),
      S ⊆ P.sites ∪ A ∧ P.sites ∪ A ⊆ closedSupportNeighborhood Q S ∧
      Disjoint P.sites A ∧ order.allPredecessors ∧
      order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
  classical
  let W := closedSupportNeighborhood Q S
  have hPW : P.sites ⊆ W := P.in_neighborhood_ab S hu hv
  let valid (A : Finset TV) : Prop := Disjoint P.sites A ∧
    ∃ order : ReadoutEightCoreOrder Q P.sites A,
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0
  let candidates := W.powerset.filter valid
  have hIni : ∅ ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.disjoint_empty_right _, .done _, trivial, rfl, rfl⟩
  obtain ⟨A, hA, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, hIni⟩
  obtain ⟨hAW, hPA, order, hAll, hSeed, hStart⟩ := Finset.mem_filter.mp hA
  let R := P.sites ∪ A
  have hRW : R ⊆ W := Finset.union_subset hPW (Finset.mem_powerset.mp hAW)
  refine ⟨A, order, ?_, hRW, hPA, hAll, hSeed, hStart⟩
  have hGrow (P' : ReadoutEightPlaquette Q) (hP' : P'.sites ⊆ W) (ha : P'.a ∈ R) (hb : P'.b ∈ R) :
      P'.sites ⊆ R := by
    let T := P'.sites \ R
    obtain ⟨next, hNext, hNSeed, hNStart⟩ := P'.grow R ha hb (fun x ↦ (torus_degree_four x).le)
    have hRT : Disjoint R T := Finset.sdiff_disjoint.symm
    have hAT : Disjoint A T := hRT.mono_left Finset.subset_union_right
    obtain ⟨longer, hLong, hLT⟩ := order.exists_append hAll next hNext hAT
    have hMem : A ∪ T ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.disjoint_union_right.mpr ⟨hPA, hRT.mono_left Finset.subset_union_left⟩,
        longer, hLong, ?_, ?_⟩
      · exact Finset.union_subset (Finset.mem_powerset.mp hAW) (Finset.sdiff_subset.trans hP')
      · simp only [hLT, ReadoutEightCoreTally.add, hSeed, hNSeed, Nat.add_zero]
      · simp only [hLT, ReadoutEightCoreTally.add, hStart, hNStart, Nat.add_zero]
    have hc := hmax _ hMem
    intro x hx
    by_contra hxR
    have hPos : 0 < T.card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxR⟩⟩
    rw [Finset.card_union_of_disjoint hAT] at hc
    omega
  exact readoutEight_plaquette_maximal_covers S R hConn hGrow hu hv P.ab
    (Finset.mem_union_left _ (by simp [ReadoutEightPlaquette.sites]))
    (Finset.mem_union_left _ (by simp [ReadoutEightPlaquette.sites]))

/-- Begin at an occupied edge and grow through genuine torus
plaquettes until the prefix covers the support. -/
theorem readoutEight_torus_plaquette_prefix (S : Finset TV)
    (hConn : ((Q).induce (S : Set TV)).Connected)
    {u v : TV} (hu : u ∈ S) (hv : v ∈ S) (hAdj : (Q).Adj u v) :
    ∃ (R : Finset TV) (order : ReadoutEightCoreOrder Q ∅ R),
      S ⊆ R ∧ R ⊆ closedSupportNeighborhood Q S ∧ order.allPredecessors ∧
        order.tally.seedPairs = 1 ∧ order.tally.startupSingles = 2 := by
  obtain ⟨P, hPa, hPb, _⟩ := readoutEight_torus_seed_plaquette S hu hv hAdj
  obtain ⟨A, tail, hS, hW, hPA, hAll, hSeed, hStart⟩ :=
    readoutEight_torus_after_square S hConn P (by rwa [hPa]) (by rwa [hPb])
  obtain ⟨first, hFirst, h₁, h₂⟩ := P.seed
  have hex : ∃ order : ReadoutEightCoreOrder Q (∅ ∪ P.sites) A,
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 := by
    rw [Finset.empty_union]
    exact ⟨tail, hAll, hSeed, hStart⟩
  obtain ⟨next, hn, h₃, h₄⟩ := hex
  obtain ⟨order, ho, ht⟩ := first.exists_append hFirst next hn hPA
  exact ⟨P.sites ∪ A, order, hS, hW, ho,
    by simp [ht, ReadoutEightCoreTally.add, h₁, h₃],
    by simp [ht, ReadoutEightCoreTally.add, h₂, h₄]⟩

/-- The native order used by the near-half theorem exists for every
connected support of size at least two. Its leftovers have exactly
one neighbor in the closed support neighborhood. -/
theorem readoutEight_torus_core_order (S : Finset TV) (hCard : 2 ≤ S.card)
    (hConn : ((Q).induce (S : Set TV)).Connected) :
    ∃ (C : Finset TV) (order : ReadoutEightCoreOrder Q ∅ C),
      S ⊆ C ∧ C ⊆ closedSupportNeighborhood Q S ∧ order.allPredecessors ∧
      order.tally.seedPairs = 1 ∧ order.tally.startupSingles = 2 ∧
      ∀ v ∈ closedSupportNeighborhood Q S \ C,
        readoutEightEarlierDegree Q (closedSupportNeighborhood Q S) v = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card_iff_nontrivial.mp (by omega : 1 < S.card)
  let _ : Nontrivial S := ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  let u : S := Classical.choice hConn.nonempty
  obtain ⟨v, hAdj⟩ := hConn.preconnected.exists_adj_of_nontrivial u
  obtain ⟨R, early, hSR, hRW, hEarly, hSeed, hStart⟩ :=
    readoutEight_torus_plaquette_prefix S hConn u.property v.property hAdj
  obtain ⟨C, tail, hC, hTail, hNSeed, hNStart, hLeaves⟩ :=
    readoutEight_complete_core S (∅ ∪ R) (hSR.trans Finset.subset_union_right) (fun v ↦ (torus_degree_four v).le)
  have hRC : Disjoint R C := by
    apply Finset.disjoint_left.mpr
    intro x hx hCx
    exact (Finset.mem_sdiff.mp (hC hCx)).2 (Finset.mem_union_right _ hx)
  obtain ⟨order, hAll, hTally⟩ := early.exists_append hEarly tail hTail hRC
  refine ⟨R ∪ C, order, hSR.trans Finset.subset_union_left, ?_, hAll, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (fun hx ↦ hRW hx) (fun hx ↦ (Finset.mem_sdiff.mp (hC hx)).1)
  · simp only [hTally, ReadoutEightCoreTally.add, hSeed, hNSeed, Nat.add_zero]
  · simp only [hTally, ReadoutEightCoreTally.add, hStart, hNStart, Nat.add_zero]
  · simpa only [Finset.empty_union] using hLeaves

end PEPSProofs.ReadoutBorn

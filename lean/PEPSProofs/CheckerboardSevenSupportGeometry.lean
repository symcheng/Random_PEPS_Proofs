import PEPSProofs.ReadoutContourCountWideDilation
import PEPSProofs.FiveFullTorusBridge
import TNLean.PEPS.TorusLatticeGraph

/-! Selected square faces and their exact edge and vertex charges for
the checkerboard routing certificate. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section OrderedGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One ordered pair per edge, with the black endpoint first. -/
def checkerboardSevenInducedEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (black : V → Bool) (H : Finset V) : Finset (V × V) :=
  (H ×ˢ H).filter fun e ↦ black e.1 = true ∧ black e.2 = false ∧ G.Adj e.1 e.2

/-- Degree in the induced graph on the actual neighborhood. -/
def checkerboardSevenInducedDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (x : V) : ℕ :=
  (H.filter (G.Adj x)).card

/-- Count threshold vertices by their incidence to the selected sides. -/
def checkerboardSevenBlackThreshold (black : V → Bool) (H : Finset V)
    (sides : Finset (V × V)) (d : ℕ) : ℕ :=
  (H.filter fun v ↦ black v = true ∧ d ≤ (sides.filter fun e ↦ e.1 = v).card).card

/-- A selected-side degree is bounded by the actual degree in the induced
graph. This is the orientation used for the black threshold charges. -/
theorem checkerboardSevenSelectedDegree_le (black : V → Bool) (H : Finset V)
    (sides : Finset (V × V)) (hsides : sides ⊆ checkerboardSevenInducedEdges G black H) (v : V) :
    (sides.filter fun e ↦ e.1 = v).card ≤ checkerboardSevenInducedDegree G H v := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨heS, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hH, _, _, hAdj⟩ := Finset.mem_filter.mp (hsides heS)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hH).2, hv ▸ hAdj⟩
  · intro e he f hf hef
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) hef

/-- Replacing actual black degrees by counts of distinct selected sides
weakens the two negative threshold charges. -/
theorem checkerboardSevenBlackThreshold_le (black : V → Bool) (H : Finset V)
    (sides : Finset (V × V)) (hsides : sides ⊆ checkerboardSevenInducedEdges G black H) (d : ℕ) :
    checkerboardSevenBlackThreshold black H sides d ≤
      (H.filter fun v ↦ black v = true ∧ d ≤ checkerboardSevenInducedDegree G H v).card := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hvH, hvBlack, hvDegree⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvH, hvBlack,
    hvDegree.trans (checkerboardSevenSelectedDegree_le black H sides hsides v)⟩

/-- Count strictly earlier neighbors in the given block order. Equal
ranks are used for the two endpoints of a dimer. -/
def checkerboardSevenEarlierDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (rank : V → ℕ) (v : V) : ℕ :=
  (H.filter fun w ↦ G.Adj v w ∧ rank w < rank v).card

/-- The internal edges retain equal deletion-block ranks. -/
def checkerboardSevenInternalEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (black : V → Bool) (H : Finset V) (rank : V → ℕ) : Finset (V × V) :=
  (checkerboardSevenInducedEdges G black H).filter fun e ↦ rank e.1 = rank e.2

omit [DecidableEq V] in
/-- Count each strict edge at its later endpoint and each tied edge once.
For a singleton/dimer order, the ties are exactly the internal dimer edges. -/
theorem checkerboardSevenInducedEdges_card (black : V → Bool)
    (hColor : ∀ u v, G.Adj u v → black u ≠ black v) (H : Finset V) (rank : V → ℕ) :
    (checkerboardSevenInducedEdges G black H).card =
      (∑ v ∈ H, checkerboardSevenEarlierDegree G H rank v) +
        (checkerboardSevenInternalEdges G black H rank).card := by
  let edge (u v : V) := black u = true ∧ black v = false ∧ G.Adj u v
  let a (u v : V) := if edge u v ∧ rank v < rank u then (1 : ℕ) else 0
  let b (u v : V) := if edge u v ∧ rank u < rank v then (1 : ℕ) else 0
  let c (u v : V) := if edge u v ∧ rank u = rank v then (1 : ℕ) else 0
  have ht (u v : V) :
      (if edge u v then (1 : ℕ) else 0) = a u v + b u v + c u v := by
    by_cases h : edge u v
    · rcases lt_trichotomy (rank u) (rank v) with hl | he | hg
      · simp [a, b, c, h, hl, hl.not_gt, hl.ne]
      · simp [a, b, c, h, he]
      · simp [a, b, c, h, hg, hg.not_gt, hg.ne']
    · simp [a, b, c, h]
  have he (u v : V) :
      (if G.Adj u v ∧ rank v < rank u then (1 : ℕ) else 0) = a u v + b v u := by
    by_cases h : G.Adj u v
    · have hColor' := hColor u v h
      cases hu : black u <;> cases hv : black v <;>
        simp_all [edge, a, b, h.symm]
    · have h' : ¬G.Adj v u := fun hv ↦ h hv.symm
      simp [a, b, edge, h, h']
  have hMain :
      (checkerboardSevenInducedEdges G black H).card =
        (∑ u ∈ H, ∑ v ∈ H, a u v) + (∑ u ∈ H, ∑ v ∈ H, b u v) +
          ∑ u ∈ H, ∑ v ∈ H, c u v := by
    simp only [checkerboardSevenInducedEdges, Finset.card_filter, Finset.sum_product]
    change (∑ u ∈ H, ∑ v ∈ H, if edge u v then 1 else 0) = _
    simp_rw [ht, Finset.sum_add_distrib]
  have hEarlier :
      (∑ v ∈ H, checkerboardSevenEarlierDegree G H rank v) =
        (∑ u ∈ H, ∑ v ∈ H, a u v) + ∑ u ∈ H, ∑ v ∈ H, b u v := by
    simp only [checkerboardSevenEarlierDegree, Finset.card_filter]
    simp_rw [he, Finset.sum_add_distrib]
    rw [show (∑ u ∈ H, ∑ v ∈ H, b v u) = ∑ u ∈ H, ∑ v ∈ H, b u v from Finset.sum_comm]
  have hInternal : (checkerboardSevenInternalEdges G black H rank).card = ∑ u ∈ H, ∑ v ∈ H, c u v := by
    simp only [checkerboardSevenInternalEdges, checkerboardSevenInducedEdges, Finset.filter_filter,
      Finset.card_filter, Finset.sum_product, c, edge, and_comm]
  rw [hMain, hEarlier, hInternal]

omit [DecidableEq V] in
/-- A selected side is charged by the actual earlier-neighbor sum and the
internal edges, with no extra lower-bound premise on that side count. -/
theorem checkerboardSevenSelectedEdges_le_block_counts (black : V → Bool)
    (hColor : ∀ u v, G.Adj u v → black u ≠ black v) (H : Finset V) (rank : V → ℕ)
    (sides : Finset (V × V)) (hsides : sides ⊆ checkerboardSevenInducedEdges G black H) :
    sides.card ≤ (∑ v ∈ H, checkerboardSevenEarlierDegree G H rank v) +
      (checkerboardSevenInternalEdges G black H rank).card :=
  (Finset.card_le_card hsides).trans_eq (checkerboardSevenInducedEdges_card black hColor H rank)

/-- Neighbors in the same block, before ordering either endpoint inside it. -/
def checkerboardSevenTiedDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (rank : V → ℕ) (v : V) : ℕ :=
  (H.filter fun w ↦ G.Adj v w ∧ rank w = rank v).card

/-- Actual offer counts from the later neighbors of a receiving vertex. The
multiplicity of a source is its own number of earlier external neighbors. -/
def checkerboardSevenOfferCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (rank : V → ℕ) (v : V) (j : Fin 4) : ℕ :=
  (H.filter fun w ↦ G.Adj v w ∧ rank v < rank w ∧
    checkerboardSevenEarlierDegree G H rank w = j.val + 1).card

omit [DecidableEq V] in
/-- If every vertex has at most four neighbors, each strictly later neighbor
of a black vertex gives exactly one offer in the correct multiplicity class. -/
theorem checkerboardSevenDegree_eq_earlier_tied_offers (H : Finset V) (rank : V → ℕ)
    (hDeg : ∀ v ∈ H, checkerboardSevenInducedDegree G H v ≤ 4) {v : V} (hv : v ∈ H) :
    checkerboardSevenInducedDegree G H v =
      checkerboardSevenEarlierDegree G H rank v + checkerboardSevenTiedDegree G H rank v +
        ∑ j : Fin 4, checkerboardSevenOfferCount G H rank v j := by
  have hEntry (w : V) :
      (if G.Adj v w then (1 : ℕ) else 0) =
        (if G.Adj v w ∧ rank w < rank v then 1 else 0) +
          (if G.Adj v w ∧ rank w = rank v then 1 else 0) +
          (if G.Adj v w ∧ rank v < rank w then 1 else 0) := by
    by_cases h : G.Adj v w
    · rcases lt_trichotomy (rank w) (rank v) with hl | he | hg
      · simp [h, hl, hl.ne, hl.not_gt]
      · simp [h, he]
      · simp [h, hg, hg.ne', hg.not_gt]
    · simp [h]
  have hPartition :
      checkerboardSevenInducedDegree G H v =
        checkerboardSevenEarlierDegree G H rank v + checkerboardSevenTiedDegree G H rank v +
          (H.filter (fun w ↦ G.Adj v w ∧ rank v < rank w)).card := by
    simp only [checkerboardSevenInducedDegree, checkerboardSevenEarlierDegree,
      checkerboardSevenTiedDegree, Finset.card_filter]
    simp_rw [hEntry, Finset.sum_add_distrib]
  rw [hPartition]
  congr 1
  simp only [checkerboardSevenOfferCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  by_cases h : G.Adj v w ∧ rank v < rank w
  · have hn : 0 < checkerboardSevenEarlierDegree G H rank w := by
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h.1.symm, h.2⟩⟩
    have hn₁ : checkerboardSevenEarlierDegree G H rank w ≤ 4 := by
      refine le_trans (Finset.card_le_card ?_) (hDeg w hw)
      intro x hx
      obtain ⟨hxH, hxA, _⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxH, hxA⟩
    let j₀ : Fin 4 := ⟨checkerboardSevenEarlierDegree G H rank w - 1, by omega⟩
    have heq (j : Fin 4) : checkerboardSevenEarlierDegree G H rank w = j.val + 1 ↔ j = j₀ := by
      rw [Fin.ext_iff]
      dsimp only [j₀]
      omega
    simp [h.1, h.2, heq]
  · have hFalse (j : Fin 4) :
        ¬(G.Adj v w ∧ rank v < rank w ∧ checkerboardSevenEarlierDegree G H rank w = j.val + 1) :=
      fun hj ↦ h ⟨hj.1, hj.2.1⟩
    simp only [h, hFalse, ite_false, Finset.sum_const_zero]

omit [DecidableEq V] in
/-- The actual later-neighbor offers balance the earlier-neighbor choices
of white sources, classified by the same external-neighbor count. -/
theorem checkerboardSevenOfferCount_balance (black : V → Bool)
    (hColor : ∀ u v, G.Adj u v → black u ≠ black v) (H : Finset V) (rank : V → ℕ) (j : Fin 4) :
    (∑ v ∈ H with black v = true, checkerboardSevenOfferCount G H rank v j) =
      ∑ w ∈ H with black w = false,
        if checkerboardSevenEarlierDegree G H rank w = j.val + 1 then j.val + 1 else 0 := by
  let good (v w : V) := G.Adj v w ∧ rank v < rank w ∧
    checkerboardSevenEarlierDegree G H rank w = j.val + 1
  have hSource (w : V) : (∑ v ∈ H, if black v = true ∧ good v w then (1 : ℕ) else 0) =
      if black w = false then
        (if checkerboardSevenEarlierDegree G H rank w = j.val + 1 then j.val + 1 else 0)
      else 0 := by
    cases hB : black w
    · have hg (v : V) :
          (black v = true ∧ good v w) ↔ (G.Adj w v ∧ rank v < rank w) ∧
            checkerboardSevenEarlierDegree G H rank w = j.val + 1 := by
        constructor
        · rintro ⟨_, hA, hr, hN⟩
          exact ⟨⟨hA.symm, hr⟩, hN⟩
        · rintro ⟨⟨hA, hr⟩, hN⟩
          have hNcol := hColor w v hA
          cases hv : black v
          · exact (hNcol (hB.trans hv.symm)).elim
          · exact ⟨rfl, hA.symm, hr, hN⟩
      simp_rw [hg]
      by_cases hN : checkerboardSevenEarlierDegree G H rank w = j.val + 1
      · simp only [hN, and_true, ite_true]
        rw [← Finset.card_filter]
        exact hN
      · simp [hN]
    · have hNot (v : V) : ¬(black v = true ∧ good v w) :=
        fun h ↦ hColor _ _ h.2.1 (h.1.trans hB.symm)
      simp [hNot]
  calc
    _ = ∑ v ∈ H, ∑ w ∈ H, if black v = true ∧ good v w then (1 : ℕ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : black v = true
      · simp only [hv, ite_true, checkerboardSevenOfferCount, good, true_and, Finset.card_filter]
      · have hFalse : black v = false := by simpa using hv
        simp [hFalse]
    _ = ∑ w ∈ H, ∑ v ∈ H, if black v = true ∧ good v w then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun w _ ↦ hSource w

/-- With the entire seed at rank zero and every other vertex at a positive
rank, only seed-seed edges are omitted by the regular block counts. The
rightmost term gives a uniform startup allowance for a seed square. -/
theorem checkerboardSevenSelectedEdges_le_block_counts_with_seed (black : V → Bool)
    (hColor : ∀ u v, G.Adj u v → black u ≠ black v) (H seed : Finset V)
    (rank : V → ℕ) (hZero : ∀ v ∈ seed, rank v = 0)
    (hPos : ∀ v ∈ H \ seed, 0 < rank v)
    (sides : Finset (V × V)) (hsides : sides ⊆ checkerboardSevenInducedEdges G black H) :
    sides.card ≤ (∑ v ∈ H \ seed, checkerboardSevenEarlierDegree G H rank v) +
      ((checkerboardSevenInternalEdges G black H rank).filter fun e ↦
        e.1 ∉ seed ∧ e.2 ∉ seed).card + seed.card ^ 2 := by
  let E := checkerboardSevenInternalEdges G black H rank
  let regular (e : V × V) := e.1 ∉ seed ∧ e.2 ∉ seed
  have hSplit := Finset.card_filter_add_card_filter_not (s := E) regular
  have hExcluded : (E.filter fun e ↦ ¬regular e) ⊆ seed ×ˢ seed := by
    intro e he
    obtain ⟨heE, hn⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, hr⟩ := Finset.mem_filter.mp heE
    obtain ⟨heH, _⟩ := Finset.mem_filter.mp heG
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp heH
    by_cases hseed₁ : e.1 ∈ seed
    · by_cases hseed₂ : e.2 ∈ seed
      · exact Finset.mem_product.mpr ⟨hseed₁, hseed₂⟩
      · have h := hPos e.2 (Finset.mem_sdiff.mpr ⟨h₂, hseed₂⟩)
        rw [← hr, hZero _ hseed₁] at h
        omega
    · have hseed₂ : e.2 ∈ seed := by by_contra hn₂; exact hn ⟨hseed₁, hn₂⟩
      have h := hPos e.1 (Finset.mem_sdiff.mpr ⟨h₁, hseed₁⟩)
      rw [hr, hZero _ hseed₂] at h
      omega
  have hTie : E.card ≤ (E.filter regular).card + seed.card ^ 2 := by
    have h := Finset.card_le_card hExcluded
    rw [Finset.card_product, ← pow_two] at h
    omega
  have hEarlier : (∑ v ∈ H, checkerboardSevenEarlierDegree G H rank v) =
      ∑ v ∈ H \ seed, checkerboardSevenEarlierDegree G H rank v := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := H) (s₂ := seed))
      (f := fun v ↦ checkerboardSevenEarlierDegree G H rank v)
    have hSame : H \ (H ∩ seed) = H \ seed := by ext v; simp
    have hSeedSum : (∑ v ∈ H ∩ seed, checkerboardSevenEarlierDegree G H rank v) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp [checkerboardSevenEarlierDegree, hZero v (Finset.mem_inter.mp hv).2]
    rw [hSame, hSeedSum, add_zero] at h
    exact h.symm
  have h := checkerboardSevenSelectedEdges_le_block_counts black hColor H rank sides hsides
  change _ ≤ _ + E.card at h
  rw [hEarlier] at h
  have hBound := h.trans (Nat.add_le_add_left hTie _)
  simpa only [E, regular, ← Nat.add_assoc] using hBound

/-- Omission of seed vertices removes at most one black threshold charge
per omitted vertex, at either degree threshold. -/
theorem checkerboardSevenBlackThreshold_le_with_seed (black : V → Bool) (H seed : Finset V)
    (sides : Finset (V × V)) (hsides : sides ⊆ checkerboardSevenInducedEdges G black H) (d : ℕ) :
    checkerboardSevenBlackThreshold black H sides d ≤
      ((H \ seed).filter fun v ↦ black v = true ∧ d ≤ checkerboardSevenInducedDegree G H v).card +
        seed.card := by
  let p (v : V) := black v = true ∧ d ≤ checkerboardSevenInducedDegree G H v
  have hsub : H.filter p ⊆ (H \ seed).filter p ∪ seed := by
    intro v hv
    obtain ⟨hH, hp⟩ := Finset.mem_filter.mp hv
    by_cases hS : v ∈ seed
    · exact Finset.mem_union_right _ hS
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hH, hS⟩, hp⟩)
  exact (checkerboardSevenBlackThreshold_le black H sides hsides d).trans
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))

end OrderedGraph

section TorusFaces

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private abbrev V := TorusVertex L L
private abbrev G := torusGraph L L

private def faceRight (v : V (L := L)) : V (L := L) := (v.1 + 1, v.2)
private def faceUp (v : V (L := L)) : V (L := L) := (v.1, v.2 + 1)
private def faceCorner (v : V (L := L)) : V (L := L) := (v.1 + 1, v.2 + 1)

private theorem faceRight_adj (v : V (L := L)) : G.Adj v (faceRight v) :=
  TNLean.PEPS.torusGraph_adj_right v.1 v.2

private theorem faceUp_adj (v : V (L := L)) : G.Adj v (faceUp v) :=
  TNLean.PEPS.torusGraph_adj_up v.1 v.2

private theorem faceRightCorner_adj (v : V (L := L)) : G.Adj (faceRight v) (faceCorner v) :=
  TNLean.PEPS.torusGraph_adj_up (v.1 + 1) v.2

private theorem faceUpCorner_adj (v : V (L := L)) : G.Adj (faceUp v) (faceCorner v) :=
  TNLean.PEPS.torusGraph_adj_right v.1 (v.2 + 1)

/-- Anchor each selected square at the lower left corner. The bottom edge,
left edge, and upper-left/upper-right/lower-right extra case implement the
same three tests as the Python routing checker. -/
def checkerboardSevenSelectedFaces (S : Finset (V (L := L))) : Finset (V (L := L)) :=
  Finset.univ.filter fun v ↦
    (v ∈ S ∧ faceRight v ∈ S) ∨ (v ∈ S ∧ faceUp v ∈ S) ∨
      (faceUp v ∈ S ∧ faceCorner v ∈ S ∧ faceRight v ∈ S)

def checkerboardSevenFaceSites (v : V (L := L)) : Finset (V (L := L)) :=
  {v, faceRight v, faceUp v, faceCorner v}

/-- The actual neighborhood used in the seven proof. -/
def checkerboardSevenFaceHalo (S : Finset (V (L := L))) : Finset (V (L := L)) :=
  S ∪ (checkerboardSevenSelectedFaces S).biUnion checkerboardSevenFaceSites

omit [Fact (1 < L)] in
/-- The manuscript's third-square rule, like the edge rules, preserves
inclusion of the occupied support. -/
theorem checkerboardSevenSelectedFaces_mono {S T : Finset (V (L := L))} (hST : S ⊆ T) :
    checkerboardSevenSelectedFaces S ⊆ checkerboardSevenSelectedFaces T := by
  intro v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hv).2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hc, hd, hb⟩
  · exact Or.inl ⟨hST ha, hST hb⟩
  · exact Or.inr (Or.inl ⟨hST ha, hST hc⟩)
  · exact Or.inr (Or.inr ⟨hST hc, hST hd, hST hb⟩)

omit [Fact (1 < L)] in
theorem checkerboardSevenFaceHalo_mono {S T : Finset (V (L := L))} (hST : S ⊆ T) :
    checkerboardSevenFaceHalo S ⊆ checkerboardSevenFaceHalo T := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvS | hvF
  · exact Finset.mem_union_left _ (hST hvS)
  · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hvF
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, checkerboardSevenSelectedFaces_mono hST hu, hvu⟩)

/-- Every occupied edge is covered by a square chosen by the actual
above-horizontal or right-of-vertical rule. -/
theorem checkerboardSevenOccupiedEdge_has_face (S : Finset (V (L := L))) {u v : V (L := L)}
    (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    ∃ w ∈ checkerboardSevenSelectedFaces S,
      u ∈ checkerboardSevenFaceSites w ∧ v ∈ checkerboardSevenFaceSites w := by
  rw [TNLean.PEPS.torusGraph_adj, TNLean.PEPS.torusHorizontalNeighbor,
    TNLean.PEPS.torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have hRight : faceRight u = v := Prod.ext hx hy
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu, hRight.symm ▸ hv⟩⟩,
      by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites, hRight]⟩
  · have hRight : faceRight v = u := Prod.ext hx hy.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hv, hRight.symm ▸ hu⟩⟩,
      by simp [checkerboardSevenFaceSites, hRight], by simp [checkerboardSevenFaceSites]⟩
  · have hUp : faceUp u = v := Prod.ext hx hy
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hu, hUp.symm ▸ hv⟩)⟩,
      by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites, hUp]⟩
  · have hUp : faceUp v = u := Prod.ext hx.symm hy
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hv, hUp.symm ▸ hu⟩)⟩,
      by simp [checkerboardSevenFaceSites, hUp], by simp [checkerboardSevenFaceSites]⟩

/-- If the support has no isolated vertex, its selected-face neighborhood
is exactly the union of the selected squares. -/
theorem checkerboardSevenFaceHalo_eq_union (S : Finset (V (L := L)))
    (h : ∀ u ∈ S, ∃ v ∈ S, G.Adj u v) :
    checkerboardSevenFaceHalo S = (checkerboardSevenSelectedFaces S).biUnion checkerboardSevenFaceSites := by
  apply Finset.union_eq_right.mpr
  intro u hu
  obtain ⟨v, hv, hAdj⟩ := h u hu
  obtain ⟨w, hw, hwu, _⟩ := checkerboardSevenOccupiedEdge_has_face S hu hv hAdj
  exact Finset.mem_biUnion.mpr ⟨w, hw, hwu⟩

private def facePairSides (v : V (L := L)) : Finset (V (L := L) × V (L := L)) :=
  {(v, faceRight v), (v, faceUp v), (faceRight v, faceCorner v), (faceUp v, faceCorner v)}

private def orientBlack (black : V (L := L) → Bool) (e : V (L := L) × V (L := L)) :
    V (L := L) × V (L := L) :=
  if black e.1 then e else e.swap

/-- The distinct sides of the selected faces, with each side counted once
even when it belongs to two faces. -/
def checkerboardSevenFaceSides (black : V (L := L) → Bool) (S : Finset (V (L := L))) :
    Finset (V (L := L) × V (L := L)) :=
  (checkerboardSevenSelectedFaces S).biUnion fun v ↦ (facePairSides v).image (orientBlack black)

private theorem faceNeighbor_mem_closed (S : Finset (V (L := L))) {u v : V (L := L)}
    (hu : u ∈ S) (h : G.Adj u v) : v ∈ closedSupportNeighborhood G S := by
  by_cases hv : v ∈ S
  · exact Finset.mem_union_left _ hv
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr h, hv⟩⟩)

/-- The actual selected-face neighborhood is contained in the one-neighbor
closed support neighborhood. -/
theorem checkerboardSevenFaceHalo_subset_closed (S : Finset (V (L := L))) :
    checkerboardSevenFaceHalo S ⊆ closedSupportNeighborhood G S := by
  intro v hv
  rcases Finset.mem_union.mp hv with hS | hFaces
  · exact Finset.mem_union_left _ hS
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hFaces
  have huS := (Finset.mem_filter.mp hu).2
  simp only [checkerboardSevenFaceSites, Finset.mem_insert, Finset.mem_singleton] at hvu
  rcases huS with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hc, hd, hb⟩
  · rcases hvu with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_left _ hb
    · exact faceNeighbor_mem_closed S ha (faceUp_adj u)
    · exact faceNeighbor_mem_closed S hb (faceRightCorner_adj u)
  · rcases hvu with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ ha
    · exact faceNeighbor_mem_closed S ha (faceRight_adj u)
    · exact Finset.mem_union_left _ hc
    · exact faceNeighbor_mem_closed S hc (faceUpCorner_adj u)
  · rcases hvu with rfl | rfl | rfl | rfl
    · exact faceNeighbor_mem_closed S hc (faceUp_adj v).symm
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_left _ hd

private theorem faceSide_facts {u : V (L := L)} {e : V (L := L) × V (L := L)}
    (he : e ∈ facePairSides u) :
    e.1 ∈ checkerboardSevenFaceSites u ∧ e.2 ∈ checkerboardSevenFaceSites u ∧ G.Adj e.1 e.2 := by
  simp only [facePairSides, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites], faceRight_adj u⟩
  · exact ⟨by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites], faceUp_adj u⟩
  · exact ⟨by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites], faceRightCorner_adj u⟩
  · exact ⟨by simp [checkerboardSevenFaceSites], by simp [checkerboardSevenFaceSites], faceUpCorner_adj u⟩

/-- Every selected side really is an edge between two vertices in the
selected-face neighborhood. -/
theorem checkerboardSevenFaceSides_subset_induced
    (black : V (L := L) → Bool) (hColor : ∀ u v, G.Adj u v → black u ≠ black v) (S : Finset (V (L := L))) :
    checkerboardSevenFaceSides black S ⊆ checkerboardSevenInducedEdges G black (checkerboardSevenFaceHalo S) := by
  intro e he
  obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hb, hAdj⟩ := faceSide_facts hf
  have hA := Finset.mem_union_right S (Finset.mem_biUnion.mpr ⟨u, hu, ha⟩)
  have hB := Finset.mem_union_right S (Finset.mem_biUnion.mpr ⟨u, hu, hb⟩)
  have hDiff := hColor _ _ hAdj
  have hFlip : ∀ a b : Bool, a ≠ b → a = true ∧ b = false ∨ a = false ∧ b = true := by decide
  rcases hFlip _ _ hDiff with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [orientBlack, h₁, ite_true]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, h₁, h₂, hAdj⟩
  · simp only [orientBlack, h₁, Bool.false_eq_true, ite_false]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hA⟩, h₂, h₁, hAdj.symm⟩

/-- The two checkerboard colors on every even torus, including seam bonds. -/
def checkerboardSevenBlack (hEven : 2 ∣ L) (phase : ZMod 2) (v : V (L := L)) : Bool :=
  decide (ZMod.castHom hEven (ZMod 2) (v.1 + v.2) = phase)

theorem checkerboardSevenBlack_adj (hEven : 2 ∣ L) (phase : ZMod 2)
    {u v : V (L := L)} (h : G.Adj u v) :
    checkerboardSevenBlack hEven phase u ≠ checkerboardSevenBlack hEven phase v := by
  let f := ZMod.castHom hEven (ZMod 2)
  let q (x : V (L := L)) := f (x.1 + x.2)
  have hFlip : ∀ a b c : ZMod 2, a + 1 = b → decide (a = c) ≠ decide (b = c) := by
    decide +kernel
  rw [TNLean.PEPS.torusGraph_adj, TNLean.PEPS.torusHorizontalNeighbor,
    TNLean.PEPS.torusVerticalNeighbor] at h
  change decide (q u = phase) ≠ decide (q v = phase)
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · apply hFlip _ _ _
    simp only [q, map_add, ← hx, map_one, hy]
    ring
  · apply Ne.symm
    apply hFlip _ _ _
    simp only [q, map_add, ← hx, map_one, ← hy]
    ring
  · apply hFlip _ _ _
    simp only [q, map_add, ← hy, map_one, hx, add_assoc]
  · apply Ne.symm
    apply hFlip _ _ _
    simp only [q, map_add, ← hy, map_one, ← hx, add_assoc]

variable [Fact (2 < L)]

/-- On the actual torus, the earlier/tied/gift decomposition applies to
every vertex of the selected-face neighborhood. -/
theorem checkerboardSevenFaceHalo_degree_eq_counts (S : Finset (V (L := L)))
    (rank : V (L := L) → ℕ) {v : V (L := L)} (hv : v ∈ checkerboardSevenFaceHalo S) :
    let H := checkerboardSevenFaceHalo S
    checkerboardSevenInducedDegree G H v =
      checkerboardSevenEarlierDegree G H rank v + checkerboardSevenTiedDegree G H rank v +
        ∑ j : Fin 4, checkerboardSevenOfferCount G H rank v j := by
  intro H
  apply checkerboardSevenDegree_eq_earlier_tied_offers H rank _ hv
  intro w _
  have hN : (H.filter (G.Adj w)) ⊆ G.neighborFinset w :=
    fun _ hz ↦ (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2
  exact (Finset.card_le_card hN).trans_eq (torus_degree_four w)

/-- The two geometric inputs to the routing certificate follow for the
actual selected faces once the local block counts are read in rank order. -/
theorem checkerboardSevenFaceGeometry_counts (hEven : 2 ∣ L) (phase : ZMod 2)
    (S : Finset (V (L := L))) (rank : V (L := L) → ℕ) :
    let black := checkerboardSevenBlack hEven phase
    let H := checkerboardSevenFaceHalo S
    let sides := checkerboardSevenFaceSides black S
    sides.card ≤ (∑ v ∈ H, checkerboardSevenEarlierDegree G H rank v) +
      (checkerboardSevenInternalEdges G black H rank).card ∧
    ∀ d : ℕ, checkerboardSevenBlackThreshold black H sides d ≤
      (H.filter fun v ↦ black v = true ∧ d ≤
        checkerboardSevenEarlierDegree G H rank v + checkerboardSevenTiedDegree G H rank v +
          ∑ j : Fin 4, checkerboardSevenOfferCount G H rank v j).card := by
  intro black H sides
  have hC : ∀ u v, G.Adj u v → black u ≠ black v := fun _ _ ↦ checkerboardSevenBlack_adj hEven phase
  have hF := checkerboardSevenFaceSides_subset_induced black hC S
  refine ⟨checkerboardSevenSelectedEdges_le_block_counts black hC H rank sides hF, fun d ↦ ?_⟩
  refine (checkerboardSevenBlackThreshold_le black H sides hF d).trans (Finset.card_le_card ?_)
  intro v hv
  obtain ⟨hVH, hB, hD⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hVH, hB,
    hD.trans_eq (checkerboardSevenFaceHalo_degree_eq_counts S rank hVH)⟩

end TorusFaces

end PEPSProofs.ReadoutBorn

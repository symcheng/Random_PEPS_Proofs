import PEPSProofs.CheckerboardStarLocality
import PEPSProofs.CheckerboardStarWhiteArms

/-! Exact cut profiles along the matrix branch through a white root's black arms. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A prefix of matrix deletions at the original arms. The set `done` records
which arms have been deleted, and `inputs b` records the legs kept at `b`. -/
inductive ArmDeletionHistory (start : Cut G) (arms : Finset V) (inputs : V → Finset V) :
    Finset V → Cut G → Prop where
  | initial : ArmDeletionHistory start arms inputs ∅ start
  | deletion {done c} (prior : ArmDeletionHistory start arms inputs done c) (b : V)
      (hb : b ∈ arms) (hSelected : b ∈ c.selected.image Prod.fst)
      (hInputs : inputs b ⊆ c.freshNeighbors b) :
      ArmDeletionHistory start arms inputs (insert b done) (c.eraseRoot b (inputs b) hInputs true)

namespace ArmDeletionHistory

variable {start c : Cut G} {arms done : Finset V} {inputs : V → Finset V}

/-- The deletion set grows by exactly the processed arms. -/
theorem removed_eq (history : ArmDeletionHistory start arms inputs done c) :
    c.removed = start.removed ∪ done := by
  induction history with
  | initial => simp
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
    change insert b priorCut.removed = _
    rw [ih]
    ext v
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

/-- Every deleted arm belongs to the original generation's selected arms. -/
theorem done_subset (history : ArmDeletionHistory start arms inputs done c) : done ⊆ arms := by
  induction history with
  | initial => exact Finset.empty_subset _
  | deletion _ _ hb _ _ ih => exact Finset.insert_subset hb ih

/-- Each retained arrival adds a selected leg. Each adjacent arrival omitted
from the input choice adds a separately traced leg. -/
theorem profile_arrivals (history : ArmDeletionHistory start arms inputs done c)
    (v : V) (hLive : v ∉ c.removed) :
    c.profile v =
      ((start.profile v).1 + (done.filter fun b ↦ v ∈ inputs b).card,
       (start.profile v).2 + (done.filter fun b ↦ G.Adj v b ∧ v ∉ inputs b).card) := by
  induction history with
  | initial => simp
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
    change v ∉ insert b priorCut.removed at hLive
    have hvb : v ≠ b := fun h ↦ hLive (Finset.mem_insert.mpr (Or.inl h))
    have hvLive : v ∉ priorCut.removed := fun h ↦ hLive (Finset.mem_insert_of_mem h)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSelected
    have hbLive := (priorCut.valid e he).2.1
    have hbDone : e.1 ∉ priorDone := by
      intro h
      apply hbLive
      rw [prior.removed_eq]
      exact Finset.mem_union_right _ h
    rw [priorCut.profile_eraseRoot_keep e.1 v hbLive hvb hvLive _ hInputs, ih hvLive]
    by_cases hRetained : v ∈ inputs e.1
    · simp [Finset.filter_insert, hRetained, Finset.card_insert_of_notMem, hbDone, Nat.add_assoc]
    · by_cases hAdj : G.Adj v e.1 <;>
        simp [Finset.filter_insert, hRetained, hAdj, Finset.card_insert_of_notMem, hbDone, Nat.add_assoc]

/-- Every retained input is a true neighbor of the arm that produced it. -/
theorem adj_of_mem_inputs (history : ArmDeletionHistory start arms inputs done c)
    {b v : V} (hb : b ∈ done) (hv : v ∈ inputs b) : G.Adj v b := by
  induction history with
  | initial => simp at hb
  | @deletion priorDone priorCut prior a ha hSelected hInputs ih =>
    rcases Finset.mem_insert.mp hb with rfl | hOld
    · exact ((G.mem_neighborFinset b v).mp (Finset.mem_sdiff.mp (hInputs hv)).1).symm
    · exact ih hOld

/-- A surviving vertex with original profile `(s,t)` and `d` incident arm
deletions has profile `(s+j,t+(d-j))` when `j` arrivals were retained. -/
theorem profile_incident (history : ArmDeletionHistory start arms inputs done c)
    (v : V) (hLive : v ∉ c.removed) :
    let d := (done.filter (G.Adj v)).card
    let j := (done.filter fun b ↦ v ∈ inputs b).card
    c.profile v = ((start.profile v).1 + j, (start.profile v).2 + (d - j)) := by
  let incident := done.filter (G.Adj v)
  have hKept : (incident.filter fun b ↦ v ∈ inputs b) = done.filter (fun b ↦ v ∈ inputs b) := by
    ext b
    simp only [incident, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, history.adj_of_mem_inputs h.1 h.2⟩, h.2⟩⟩
  have hSplit := Finset.card_filter_add_card_filter_not (s := incident) (fun b ↦ v ∈ inputs b)
  rw [hKept, Finset.filter_filter] at hSplit
  dsimp only [incident] at hSplit
  dsimp only
  rw [history.profile_arrivals v hLive]
  congr 1
  omega

/-- At a scalar exit, a retained input has one selected leg and all its
previous cut legs are traced, including all earlier arm arrivals. -/
theorem profile_scalar_exit (history : ArmDeletionHistory start arms inputs done c)
    (b : V) (hb : b ∉ c.removed) (K : Finset V) (hK : K ⊆ c.freshNeighbors b)
    {v : V} (hv : v ∈ K) :
    (c.eraseRoot b K hK false).profile v =
      (1, (start.profile v).1 + (start.profile v).2 + (done.filter (G.Adj v)).card) := by
  have hLive := (Finset.mem_sdiff.mp (hK hv)).2
  have hCount : (done.filter fun a ↦ v ∈ inputs a).card ≤ (done.filter (G.Adj v)).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨haDone, haInput⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haDone, history.adj_of_mem_inputs haDone haInput⟩
  rw [c.profile_eraseRoot_scalar_selected b K hK hb hv, history.profile_incident v hLive]
  congr 1
  omega

/-- A surviving vertex nonadjacent to the arms keeps its original profile. -/
theorem profile_eq_of_not_adj (history : ArmDeletionHistory start arms inputs done c)
    (v : V) (hLive : v ∉ c.removed) (hAdj : ∀ b ∈ arms, ¬G.Adj v b) :
    c.profile v = start.profile v := by
  induction history with
  | initial => rfl
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
    change v ∉ insert b priorCut.removed at hLive
    have hvb : v ≠ b := fun h ↦ hLive (Finset.mem_insert.mpr (Or.inl h))
    have hvLive : v ∉ priorCut.removed := fun h ↦ hLive (Finset.mem_insert_of_mem h)
    exact (priorCut.profile_eraseRoot_keep_of_not_adj b v hvb (hAdj b hb) _ hInputs).trans (ih hvLive)

/-- Deleting nonadjacent arms leaves the candidate inputs unchanged. -/
theorem freshNeighbors_eq_of_not_adj (history : ArmDeletionHistory start arms inputs done c)
    (v : V) (hAdj : ∀ b ∈ arms, ¬G.Adj v b) : c.freshNeighbors v = start.freshNeighbors v := by
  rw [freshNeighbors, history.removed_eq, freshNeighbors]
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun h ↦ ⟨h.1, fun hb ↦ h.2 (Or.inl hb)⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  intro hb
  exact hb.elim h.2 (fun hDone ↦ hAdj b (history.done_subset hDone) ((G.mem_neighborFinset v b).mp h.1))

end ArmDeletionHistory

/-- An unprocessed black arm still has one selected leg, the original traced
leg count, and the same possible inputs as at the start of the arm sequence. -/
theorem whiteRoot_armHistory_remaining_arm (old : Cut G) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (hxLive : x ∉ old.removed) (J : Finset V)
    (hJ : J ⊆ old.freshNeighbors x) (keep : Bool) {inputs : V → Finset V} {done : Finset V}
    {c : Cut G} (history : ArmDeletionHistory (old.eraseRoot x J hJ keep) J inputs done c)
    {b : V} (hb : b ∈ J) (hNotDone : b ∉ done) :
    c.profile b = (1, (old.profile b).2) ∧
      c.freshNeighbors b = (old.eraseRoot x J hJ keep).freshNeighbors b := by
  have hSelected (a : V) (ha : a ∈ J) :
      (a, x) ∈ (old.eraseRoot x J hJ keep).blackSelected black := by
    rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ keep]
    exact Finset.mem_image_of_mem _ ha
  have hbLive : b ∉ c.removed := by
    rw [history.removed_eq]
    have hEdge := (old.eraseRoot x J hJ keep).valid (b, x) (mem_blackSelected.mp (hSelected b hb)).1
    exact fun h ↦ (Finset.mem_union.mp h).elim hEdge.2.1 hNotDone
  have hAdj (a : V) (ha : a ∈ J) : ¬G.Adj b a := by
    intro h
    exact hColor h ((mem_blackSelected.mp (hSelected b hb)).2.trans
      (mem_blackSelected.mp (hSelected a ha)).2.symm)
  exact ⟨(history.profile_eq_of_not_adj b hbLive hAdj).trans
      (old.whiteRoot_eraseRoot_arm_profile black hWhite hColor x hx hxLive J hJ keep hb),
    history.freshNeighbors_eq_of_not_adj b hAdj⟩

private theorem whiteRoot_matrix_armHistory_start_profile (old : Cut G) (black : V → Bool)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) {inputs : V → Finset V} {done : Finset V}
    {c : Cut G} (history : ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (v : V) (hv : black v = false) (hLive : v ∉ c.removed) :
    (old.eraseRoot x J hJ true).profile v = old.profile v := by
  have hvx : v ≠ x := by
    intro h
    apply hLive
    rw [h, history.removed_eq]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hAdj : ¬G.Adj v x := fun h ↦ hColor h (hv.trans hx.symm)
  exact old.profile_eraseRoot_keep_of_not_adj x v hvx hAdj J hJ

/-- At a surviving white site, the profile formula can start from the cut
before the white root's matrix deletion. -/
theorem whiteRoot_matrix_armHistory_profile (old : Cut G) (black : V → Bool)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) {inputs : V → Finset V} {done : Finset V}
    {c : Cut G} (history : ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (v : V) (hv : black v = false) (hLive : v ∉ c.removed) :
    let d := (done.filter (G.Adj v)).card
    let j := (done.filter fun b ↦ v ∈ inputs b).card
    c.profile v = ((old.profile v).1 + j, (old.profile v).2 + (d - j)) := by
  simpa only [whiteRoot_matrix_armHistory_start_profile old black hColor x hx J hJ history v hv hLive] using
    history.profile_incident v hLive

/-- At a black scalar exit, a retained white input has type `(1,s+t+d)`,
with `(s,t)` measured before the first white deletion. -/
theorem whiteRoot_matrix_armHistory_scalar_exit (old : Cut G) (black : V → Bool)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ old.freshNeighbors x) {inputs : V → Finset V} {done : Finset V}
    {c : Cut G} (history : ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done c)
    (b : V) (hb : b ∉ c.removed) (hBlack : black b = true)
    (K : Finset V) (hK : K ⊆ c.freshNeighbors b) {v : V} (hv : v ∈ K) :
    (c.eraseRoot b K hK false).profile v =
      (1, (old.profile v).1 + (old.profile v).2 + (done.filter (G.Adj v)).card) := by
  obtain ⟨hNear, hLive⟩ := Finset.mem_sdiff.mp (hK hv)
  have hAdj := (G.mem_neighborFinset b v).mp hNear
  have hWhite : black v = false := by
    cases h : black v
    · rfl
    · exact (hColor hAdj (hBlack.trans h.symm)).elim
  simpa only [whiteRoot_matrix_armHistory_start_profile old black hColor x hx J hJ history v hWhite hLive] using
    history.profile_scalar_exit b hb K hK hv

end PEPSProofs.FrontierFive.Cut

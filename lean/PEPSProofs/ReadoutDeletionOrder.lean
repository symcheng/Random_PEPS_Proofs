import PEPSProofs.ReadoutDeletionPlan
import PEPSProofs.ReadoutContourCountPeeling
import TNLean.PEPS.Examples.HoneycombCluster

/-! A predecessor in the opened support graph supplies a closed virtual
leg of the original graph. Skipping inactive sites preserves this fact. -/

open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {D : ℕ}

def deletionPredecessorLegs (R : Finset V) (v : V) : Finset (IncidentEdge G v) :=
  Finset.univ.filter fun e ↦ e.other G ∈ R ∧ H.Adj v (e.other G)

theorem deletionPredecessorLegs_card (hHG : H ≤ G) (R : Finset V) (v : V) :
    (deletionPredecessorLegs (G := G) (H := H) R v).card = supportDegree H R v := by
  unfold deletionPredecessorLegs supportDegree
  apply Finset.card_bij (fun e _ ↦ e.other G)
  · intro e he
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp he).2
  · intro x _ y _ h
    apply (incidentEdgeEquivNeighborFinset G v).injective
    exact Subtype.ext h
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    let f : G.neighborFinset v := ⟨u, (G.mem_neighborFinset v u).mpr (hHG hu'.2)⟩
    let e := (incidentEdgeEquivNeighborFinset G v).symm f
    have he : e.other G = u := congrArg Subtype.val ((incidentEdgeEquivNeighborFinset G v).apply_symm_apply f)
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hu'⟩, he⟩

theorem deletionPredecessorLegs_closed (R U : Finset V) (v : V)
    (e : IncidentEdge G v) (he : e ∈ deletionPredecessorLegs (G := G) (H := H) R v) :
    ∃ w, v ≠ w ∧ w ∉ U \ R ∧ ∃ f : IncidentEdge G w, e.val = f.val := by
  have hR := (Finset.mem_filter.mp he).2.1
  refine ⟨e.other G, G.ne_of_adj (e.adj_other G), fun h ↦ (Finset.mem_sdiff.mp h).2 hR, ?_⟩
  refine ⟨⟨e.val, ?_⟩, rfl⟩
  rcases e.property with h | h
  · exact Or.inr (by simp [IncidentEdge.other, h])
  · have hn : e.val.val.1 ≠ v := fun ha ↦ (ne_of_lt e.val.property.1) (ha.trans h.symm)
    exact Or.inl (by simp [IncidentEdge.other, hn])

namespace NativeDeletionPlan

def append : {U T W : Finset V} → NativeDeletionPlan G D U T → NativeDeletionPlan G D T W → NativeDeletionPlan G D U W
  | _, _, _, .stop _, p => p
  | _, _, _, .step v hv S hd hs tail, p => .step v hv S hd hs (append tail p)

def siteCount : {U T : Finset V} → NativeDeletionPlan G D U T → ℕ
  | _, _, .stop _ => 0
  | _, _, .step _ _ _ _ _ tail => 1 + siteCount tail

def oneLegCount : {U T : Finset V} → NativeDeletionPlan G D U T → ℕ
  | _, _, .stop _ => 0
  | _, _, .step _ _ S _ _ tail => (if S.card = 1 then 1 else 0) + oneLegCount tail

omit [Fintype V] in
theorem siteCount_append {U T W : Finset V} (p : NativeDeletionPlan G D U T) (q : NativeDeletionPlan G D T W) :
    (p.append q).siteCount = p.siteCount + q.siteCount := by
  induction p with
  | stop => simp [append, siteCount]
  | step v hv S hd hs tail ih => simp [append, siteCount, ih, Nat.add_assoc]

omit [Fintype V] in
theorem oneLegCount_append {U T W : Finset V} (p : NativeDeletionPlan G D U T) (q : NativeDeletionPlan G D T W) :
    (p.append q).oneLegCount = p.oneLegCount + q.oneLegCount := by
  induction p with
  | stop => simp [append, oneLegCount]
  | step v hv S hd hs tail ih => simp [append, oneLegCount, ih, Nat.add_assoc]

omit [Fintype V] in
theorem siteCount_cast_start {U U' T : Finset V} (h : U = U') (p : NativeDeletionPlan G D U T) :
    (h ▸ p : NativeDeletionPlan G D U' T).siteCount = p.siteCount := by subst U'; rfl

omit [Fintype V] in
theorem oneLegCount_cast_start {U U' T : Finset V} (h : U = U') (p : NativeDeletionPlan G D U T) :
    (h ▸ p : NativeDeletionPlan G D U' T).oneLegCount = p.oneLegCount := by subst U'; rfl

omit [Fintype V] in
theorem siteCount_cast_end {U T T' : Finset V} (p : NativeDeletionPlan G D U T) (h : T = T') :
    (h ▸ p : NativeDeletionPlan G D U T').siteCount = p.siteCount := by subst T'; rfl

omit [Fintype V] in
theorem oneLegCount_cast_end {U T T' : Finset V} (p : NativeDeletionPlan G D U T) (h : T = T') :
    (h ▸ p : NativeDeletionPlan G D U T').oneLegCount = p.oneLegCount := by subst T'; rfl

end NativeDeletionPlan

omit [Fintype V] in
private theorem deletion_after_append (U R : Finset V) (v : V) (hv : v ∉ R) (hvU : v ∈ U) :
    insert v (U \ insert v R) = U \ R := by
  ext w
  by_cases hw : w = v
  · subst w
    simp [hv, hvU]
  · simp [hw]

/-- Append a vertex with at least one predecessor, skipping it if it is
already inactive in the original denominator. -/
theorem deletionPlan_extend (hHG : H ≤ G) {U R : Finset V} {v : V}
    (hv : v ∉ R) (hp : 0 < supportDegree H R v) (hD : 5 ≤ D)
    (plan : NativeDeletionPlan G D U (U \ R)) :
    ∃ p : NativeDeletionPlan G D U (U \ insert v R),
      p.oneLegCount ≤ plan.oneLegCount + (if supportDegree H R v = 1 then 1 else 0) ∧
      p.siteCount ≤ plan.siteCount + 1 := by
  by_cases hvU : v ∈ U
  · let S := deletionPredecessorLegs (G := G) (H := H) R v
    have hCard : S.card = supportDegree H R v := deletionPredecessorLegs_card hHG R v
    have hLeg : 4 < D ^ S.card := by
      have hd : D ≤ D ^ S.card := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < D) (show 1 ≤ S.card by omega)
      omega
    let T := U \ insert v R
    have hvT : v ∉ T := fun ht ↦ (Finset.mem_sdiff.mp ht).2 (Finset.mem_insert_self _ _)
    have hC (e) (he : e ∈ S) :
        ∃ w, v ≠ w ∧ w ∉ T ∧ ∃ f : IncidentEdge G w, e.val = f.val := by
      obtain ⟨w, hvw, hw, f, hef⟩ := deletionPredecessorLegs_closed (H := H) R U v e he
      refine ⟨w, hvw, fun ht ↦ hw ?_, f, hef⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ht).1,
        fun h ↦ (Finset.mem_sdiff.mp ht).2 (Finset.mem_insert_of_mem h)⟩
    let last : NativeDeletionPlan G D (insert v T) T := .step v hvT S hLeg hC (.stop _)
    have hEq := deletion_after_append U R v hv hvU
    let plan' : NativeDeletionPlan G D U T := plan.append (hEq ▸ last)
    refine ⟨plan', ?_, ?_⟩
    · dsimp only [plan']
      rw [NativeDeletionPlan.oneLegCount_append, NativeDeletionPlan.oneLegCount_cast_start]
      simp [last, NativeDeletionPlan.oneLegCount, hCard]
    · dsimp only [plan']
      rw [NativeDeletionPlan.siteCount_append, NativeDeletionPlan.siteCount_cast_start]
      simp [last, NativeDeletionPlan.siteCount]
  · have hEq : U \ insert v R = U \ R := by
      ext w
      by_cases hw : w = v
      · subst w
        simp [hvU]
      · simp [hw]
    rw [hEq]
    exact ⟨plan, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- The opened support supplies the mixed denominator order even when
sites outside the ball are skipped. -/
theorem deletionPlan_of_rootedPeeling (hHG : H ≤ G) {r : V} {R : Finset V} {k : ℕ}
    (p : RootedPeeling H r R k) (U : Finset V) (hr : r ∉ U) (hD : 5 ≤ D) :
    ∃ plan : NativeDeletionPlan G D U (U \ R), plan.oneLegCount ≤ k ∧ plan.siteCount ≤ R.card := by
  induction p with
  | root =>
      have hU : U \ {r} = U := by simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hr]
      rw [hU]
      exact ⟨.stop _, by simp [NativeDeletionPlan.oneLegCount, NativeDeletionPlan.siteCount]⟩
  | @append R k v p hv hp hle ih =>
      obtain ⟨plan, hk, hn⟩ := ih
      obtain ⟨p, hp₁, hp₂⟩ := deletionPlan_extend hHG hv hp hD plan
      refine ⟨p, ?_, ?_⟩
      · omega
      · rw [Finset.card_insert_of_notMem hv]
        omega

end PEPSProofs.ReadoutBorn

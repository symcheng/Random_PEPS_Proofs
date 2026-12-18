import PEPSProofs.BornTiltDeletionOrder
import PEPSProofs.BornTiltDeletionRecursion

/-! Compile the breadth-first order into the actual deletion plan, preserving
the postdeletion mask and the local cost coefficient at each site. -/

open TNLean.PEPS (IncidentEdge)
open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.BornDeletionOrder

variable {V : Type*}
variable {G : SimpleGraph V} {W : Finset V} {root : W}
variable (O : BornDeletionOrder G W root)

private def earlierAdjacent (i : Fin W.card) : Finset (Fin W.card) := by
  classical
  exact Finset.univ.filter (fun j ↦ j < i ∧ G.Adj (O.enumerate j).val (O.enumerate i).val)

private theorem mem_earlierAdjacent (i j : Fin W.card) : j ∈ O.earlierAdjacent i ↔
    j < i ∧ G.Adj (O.enumerate j).val (O.enumerate i).val := by
  classical
  simp [earlierAdjacent]

private theorem earlierAdjacent_nonempty (i : Fin W.card) (hi : i.val ≠ 0) : (O.earlierAdjacent i).Nonempty := by
  obtain ⟨j, hj, he⟩ := O.earlier_neighbor i hi
  exact ⟨j, (O.mem_earlierAdjacent i j).mpr ⟨hj, he⟩⟩

/-- The first adjacent site in the schedule prior to a nonroot site. -/
def firstPredecessor (i : Fin W.card) (hi : i.val ≠ 0) : Fin W.card :=
  (O.earlierAdjacent i).min' (O.earlierAdjacent_nonempty i hi)

theorem firstPredecessor_spec (i : Fin W.card) (hi : i.val ≠ 0) : O.firstPredecessor i hi < i ∧
    G.Adj (O.enumerate (O.firstPredecessor i hi)).val (O.enumerate i).val :=
  (O.mem_earlierAdjacent i _).mp (Finset.min'_mem _ _)

theorem firstPredecessor_le (i j : Fin W.card) (hi : i.val ≠ 0) (hj : j < i)
    (hadj : G.Adj (O.enumerate j).val (O.enumerate i).val) : O.firstPredecessor i hi ≤ j :=
  Finset.min'_le _ _ ((O.mem_earlierAdjacent i j).mpr ⟨hj, hadj⟩)

variable [LinearOrder V]

private def firstClosedLeg (i : Fin W.card) (hi : i.val ≠ 0) : IncidentEdge G (O.enumerate i).val :=
  let hAdj := (O.firstPredecessor_spec i hi).2
  ⟨ManyBody.Edge.ofAdj hAdj,
    (ManyBody.Edge.ofAdj_endpoints hAdj).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)⟩

/-- The first site uses the open-cavity estimate. Every other site selects
the actual leg to its earliest deleted neighbor. -/
def selectedLegs (i : Fin W.card) : Finset (IncidentEdge G (O.enumerate i).val) :=
  if hi : i.val = 0 then ∅ else {O.firstClosedLeg i hi}

@[simp] theorem selectedLegs_card (i : Fin W.card) :
    (O.selectedLegs i).card = if i.val = 0 then 0 else 1 := by
  by_cases hi : i.val = 0 <;> simp [selectedLegs, hi]

variable [Fintype V]

theorem selectedLegs_closed (i : Fin W.card) :
    BornCommonClosed (O.enumerate i).val (O.remaining Finset.univ (i.val + 1)) (O.selectedLegs i) := by
  by_cases hi : i.val = 0
  · simp [selectedLegs, hi, BornCommonClosed]
  · intro e he
    have heq : e = O.firstClosedLeg i hi := by simpa [selectedLegs, hi] using he
    subst e
    let j := O.firstPredecessor i hi
    obtain ⟨hj, hadj⟩ := O.firstPredecessor_spec i hi
    have hOut : (O.enumerate j).val ∉ O.remaining Finset.univ (i.val + 1) := by
      intro h
      have hle := ((O.mem_remaining_enumerate Finset.univ (i.val + 1) j).mp h).2
      exact (not_lt_of_ge (Nat.le_of_succ_le hle)) hj
    let f : IncidentEdge G (O.enumerate j).val := ⟨ManyBody.Edge.ofAdj hadj,
      (ManyBody.Edge.ofAdj_endpoints hadj).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)⟩
    exact ⟨(O.enumerate j).val, hadj.ne.symm, hOut, f, rfl⟩

private theorem current_not_mem_postdelete (i : Fin W.card) :
    (O.enumerate i).val ∉ O.remaining Finset.univ (i.val + 1) := by
  simp [O.mem_remaining_enumerate]

theorem insert_postdelete (i : Fin W.card) :
    insert (O.enumerate i).val (O.remaining Finset.univ (i.val + 1)) = O.remaining Finset.univ i.val := by
  rw [O.remaining_succ, Finset.insert_erase]
  simp [O.mem_remaining_enumerate]

/-- The target mask evolves by the same prefix deletions, even when it
omits some of the sites present in the traced mask. -/
theorem target_remaining (X : Finset V) (i : ℕ) :
    X ∩ O.remaining Finset.univ i = O.remaining X i := by
  ext v
  simp [remaining]

@[simp] theorem mem_target_postdelete (X : Finset V) (i j : Fin W.card) :
    (O.enumerate j).val ∈ X ∩ O.remaining Finset.univ (i.val + 1) ↔
      (O.enumerate j).val ∈ X ∧ i < j := by
  rw [O.target_remaining, O.mem_remaining_enumerate]
  rfl

@[simp] theorem current_mem_target_iff (X : Finset V) (i : Fin W.card) :
    (O.enumerate i).val ∈ X ∩ O.remaining Finset.univ i.val ↔ (O.enumerate i).val ∈ X := by
  rw [O.target_remaining, O.mem_remaining_enumerate]
  simp

/-- The target insertion is present precisely at the scheduled sites in
`X`. All other steps leave the target active set unchanged. -/
theorem target_before_delete (X : Finset V) (i : Fin W.card) :
    X ∩ O.remaining Finset.univ i.val =
      if (O.enumerate i).val ∈ X then insert (O.enumerate i).val (X ∩ O.remaining Finset.univ (i.val + 1))
      else X ∩ O.remaining Finset.univ (i.val + 1) := by
  rw [← O.insert_postdelete i]
  ext v
  by_cases h : (O.enumerate i).val ∈ X <;>
    simp only [Finset.mem_inter, Finset.mem_insert, h, ite_true, ite_false] <;> grind

variable [DecidableRel G.Adj]

private def castStart {A B T : Finset V} (h : A = B) (P : BornTiltDeletionPlan G A T) :
    BornTiltDeletionPlan G B T := h ▸ P

omit [Fintype V] in
private theorem cost_castStart {A B T : Finset V} (h : A = B) (P : BornTiltDeletionPlan G A T)
    (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞) :
    (castStart h P).cost c = P.cost c := by
  cases h
  rfl

/-- The scheduled plan starting just after deleting the first `i` sites. -/
def planFrom (i : ℕ) (hi : i ≤ W.card) :
    BornTiltDeletionPlan G (O.remaining Finset.univ i) (Finset.univ \ W) :=
  if h : i < W.card then
    let j : Fin W.card := ⟨i, h⟩
    castStart (O.insert_postdelete j) <|
      .step (O.enumerate j).val (O.current_not_mem_postdelete j) (O.selectedLegs j) (O.selectedLegs_closed j)
        (planFrom (i + 1) (Nat.succ_le_of_lt h))
  else
    have he : i = W.card := Nat.le_antisymm hi (Nat.le_of_not_gt h)
    have hend : (Finset.univ : Finset V) \ W = O.remaining Finset.univ i := by
      rw [he, O.remaining_end]
    castStart hend (.stop (Finset.univ \ W))
termination_by W.card - i
decreasing_by omega

/-- Every factor in the plan cost sees the active mask after its own site
was removed, with the factor family indexed by the original schedule. -/
theorem planFrom_cost (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (i : ℕ) (hi : i ≤ W.card) :
    (O.planFrom i hi).cost c = ∏ j ∈ (Finset.univ.filter fun j : Fin W.card ↦ i ≤ j.val),
      c (O.enumerate j).val (O.remaining Finset.univ (j.val + 1)) (O.selectedLegs j) := by
  rw [planFrom]
  split
  · rename_i h
    dsimp only
    rw [cost_castStart, BornTiltDeletionPlan.cost, planFrom_cost c (i + 1) (Nat.succ_le_of_lt h)]
    let j : Fin W.card := ⟨i, h⟩
    have hj : j ∉ (Finset.univ.filter fun k : Fin W.card ↦ i + 1 ≤ k.val) := by simp [j]
    have hRange : (Finset.univ.filter fun k : Fin W.card ↦ i ≤ k.val) =
        insert j (Finset.univ.filter fun k : Fin W.card ↦ i + 1 ≤ k.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [j]
      omega
    rw [hRange, Finset.prod_insert hj]
  · rename_i h
    have hRange : (Finset.univ.filter fun k : Fin W.card ↦ i ≤ k.val) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k _ hk
      exact h (hk.trans_lt k.isLt)
    rw [cost_castStart, BornTiltDeletionPlan.cost, hRange, Finset.prod_empty]
termination_by W.card - i
decreasing_by omega

/-- Remove exactly `W` from the full active set in breadth-first order. -/
def scheduledPlan : BornTiltDeletionPlan G Finset.univ (Finset.univ \ W) :=
  castStart (O.remaining_zero Finset.univ) (O.planFrom 0 (Nat.zero_le _))

theorem scheduledPlan_cost (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞) :
    O.scheduledPlan.cost c = ∏ j : Fin W.card,
      c (O.enumerate j).val (O.remaining Finset.univ (j.val + 1)) (O.selectedLegs j) := by
  rw [scheduledPlan, cost_castStart, O.planFrom_cost]
  simp

/-- The sequential integral bound needs one local estimate per scheduled
site. Each estimate uses the actual masks before and after its deletion. -/
theorem scheduledPlan_weighted_bound {D p : ℕ} (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V) (q l : ℝ)
    (b : Fin W.card → ℝ≥0∞)
    (hLocal : ∀ i : Fin W.card, let v := (O.enumerate i).val
      ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
        (∫⁻ f, bornTiltDeletionWeight H K y a X (O.remaining Finset.univ i.val)
          (O.remaining Finset.univ (i.val + 1)) q l ((gaussianGraphSplit G D p v).symm (r, f))
          ∂gaussianGraphSiteLaw G D p v) ≤ b i)
    (E : gaussianGraphSamples G D p → ℝ≥0∞) (hE : Measurable E)
    (hExterior : ∀ z z', (∀ v ∉ W, z v = z' v) → E z = E z') :
    (∫⁻ z, E z * bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z
      ∂gaussianGraphLaw G D p) ≤ (∏ i, b i) * ∫⁻ z, E z ∂gaussianGraphLaw G D p := by
  let c (v : V) (U : Finset V) (_S : Finset (IncidentEdge G v)) : ℝ≥0∞ :=
    if hv : v ∈ W then
      let i := O.enumerate.symm ⟨v, hv⟩
      if U = O.remaining Finset.univ (i.val + 1) then b i else ⊤
    else ⊤
  have hc (v : V) (U : Finset V) (_hv : v ∉ U) (S : Finset (IncidentEdge G v))
      (_hS : BornCommonClosed v U S) :
      ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
        (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U q l
          ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤ c v U S := by
    by_cases hvW : v ∈ W
    · let i := O.enumerate.symm ⟨v, hvW⟩
      have hcStep : c v U S = if U = O.remaining Finset.univ (i.val + 1) then b i else ⊤ := by
        simp only [c, dite_eq_left hvW]
        rfl
      by_cases hU : U = O.remaining Finset.univ (i.val + 1)
      · have hIndex : (O.enumerate i).val = v := by simp [i]
        have hInsert : insert v (O.remaining Finset.univ (i.val + 1)) = O.remaining Finset.univ i.val := by
          simpa only [hIndex] using O.insert_postdelete i
        rw [hcStep, ite_eq_left hU, hU, hInsert]
        let localBound (u : V) : Prop :=
          ∀ᵐ r ∂gaussianGraphOutsideLaw G D p u,
            (∫⁻ f, bornTiltDeletionWeight H K y a X (O.remaining Finset.univ i.val)
              (O.remaining Finset.univ (i.val + 1)) q l ((gaussianGraphSplit G D p u).symm (r, f))
              ∂gaussianGraphSiteLaw G D p u) ≤ b i
        have hOn : localBound (O.enumerate i).val := hLocal i
        exact hIndex ▸ hOn
      · rw [hcStep, ite_eq_right hU]
        exact ae_of_all _ fun _ ↦ le_top
    · exact ae_of_all _ fun _ ↦ by simp [c, hvW]
  have hCost : O.scheduledPlan.cost c = ∏ i, b i := by
    rw [O.scheduledPlan_cost]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [c, (O.enumerate i).property]
  have hOutsideSet : (Finset.univ : Finset V) \ (Finset.univ \ W) = W := by
    ext v
    simp
  have h := bornTiltDeletionPlan_weighted_bound hD hp H K y a X q l c hc O.scheduledPlan E hE
    (by simpa only [hOutsideSet] using hExterior)
  exact h.trans_eq (by rw [hCost])

end PEPSProofs.ReadoutBorn.BornDeletionOrder

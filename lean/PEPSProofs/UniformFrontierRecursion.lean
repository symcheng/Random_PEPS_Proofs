import PEPSProofs.UniformFrontierGeometry

/-! Apply the rational frontier certificates to the cut-indexed deletion recurrence. -/

open scoped BigOperators

namespace PEPSProofs.UniformFrontier

open FrontierFive (Cut fresh rootTypes)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Reference.weight_nonneg (b : Reference) (n : ℕ) : 0 ≤ b.weight n := by
  by_cases h : 0 < n
  · exact (b.weight_bounds h).1.le
  · rw [show n = 0 by omega, b.weight_zero]

theorem Reference.charge_nonneg (b : Reference) (root : FrontierFive.Profile)
    (hroot : root ∈ rootTypes) :
    0 ≤ matrixCharge b.bond b.physical root.1 root.2 ∧
      0 ≤ scalarCharge b.bond b.physical root.1 root.2 ∧ 0 ≤ haar b.bond b.physical root.1 root.2 := by
  have h : ∀ (b : Reference), ∀ root ∈ rootTypes,
      0 ≤ matrixCharge b.bond b.physical root.1 root.2 ∧
        0 ≤ scalarCharge b.bond b.physical root.1 root.2 ∧ 0 ≤ haar b.bond b.physical root.1 root.2 := by
    decide +kernel
  exact h b root hroot

noncomputable def Reference.childErrorSum (b : Reference) (c : Cut G) (x : V)
    (keep : Bool) (error : Cut G → ℝ) : ℝ :=
  ∑ J ∈ (c.freshNeighbors x).powerset,
    (1 / (b.bond : ℝ)) ^ ((c.freshNeighbors x).card - J.card) * error (c.child x J keep)

theorem Reference.childErrorSum_le (b : Reference) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (keep : Bool) (error : Cut G → ℝ) (K : ℝ)
    (hchild : ∀ J, error (c.child x J keep) ≤ K * (b.weight (c.child x J keep).selected.card : ℝ)) :
    b.childErrorSum c x keep error ≤
      K * (b.inputWeight (c.freshNeighbors x).card (if keep then c.spectatorLegCount x else 0) : ℝ) := by
  rw [Reference.childErrorSum, ← b.inputWeight_eq_sum_powerset, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  have h := hchild J
  rw [c.child_selected_card x hx J (Finset.mem_powerset.mp hJ) keep] at h
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Local analytic estimates for errors of the actual projected cut states.
The constants are bounded at a reference dimension before applying this recursion. -/
structure LocalBounds (b : Reference) (w : V) (error : Cut G → ℝ) : Prop where
  initial : ∀ c, error c ≤ 40 * (b.weight c.selected.card : ℝ)
  empty : ∀ c, c.selected = ∅ → error c ≤ 0
  contact : ∀ (c : Cut G) (x : V), x ≠ w → 0 < (c.profile x).1 →
    (∀ v, (c.profile v).1 ≤ (c.profile x).1) → (c.freshNeighbors x).Nonempty →
    let o := (c.profile x).1
    let t := (c.profile x).2
    let spectators := ∏ v ∈ c.spectatorSites x, (haar b.bond b.physical (c.profile v).1 0 : ℝ)
    error c ≤ (Real.sqrt ((matrixCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x true error) +
      Real.sqrt ((scalarCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x false error * spectators)) ^ 2
  detached : ∀ (c : Cut G) (x : V), x ≠ w → 0 < (c.profile x).1 → c.freshNeighbors x = ∅ →
    error c ≤ (haar b.bond b.physical (c.profile x).1 (c.profile x).2 : ℝ) * error (c.child x ∅ true)

private theorem Reference.spectatorHaar_nonneg (b : Reference) (c : Cut G) (x : V)
    (hdegree : ∀ v, G.degree v = 4) :
    0 ≤ ∏ v ∈ c.spectatorSites x, (haar b.bond b.physical (c.profile v).1 0 : ℝ) := by
  refine Finset.prod_nonneg fun v hv ↦ ?_
  have hp := (Finset.mem_filter.mp hv).2
  have ht : ((c.profile v).1, 0) ∈ rootTypes := by
    have hs := c.profile_fresh_sum v
    rw [hdegree v] at hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (by decide : 0 < 5)⟩, hp, ?_⟩ <;> omega
  exact Rat.cast_nonneg.mpr (b.charge_nonneg _ ht).2.2

private theorem Reference.inputWeight_nonneg (b : Reference) (i r : ℕ) : 0 ≤ b.inputWeight i r :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (b.weight_nonneg _)

private theorem Reference.contact_step (b : Reference) (hdegree : ∀ v, G.degree v = 4)
    (w : V) (error : Cut G → ℝ) (bounds : LocalBounds b w error)
    (c : Cut G) (x : V) (hne : x ≠ w) (hsel : 0 < (c.profile x).1)
    (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1) (hcontact : (c.freshNeighbors x).Nonempty)
    (K : ℝ) (hK : 0 ≤ K)
    (hchild : ∀ J keep, error (c.child x J keep) ≤ K * (b.weight (c.child x J keep).selected.card : ℝ)) :
    error c ≤ (b.rate : ℝ) * K * (b.weight c.selected.card : ℝ) := by
  have hx := c.root_not_removed x hsel
  have hr := c.rootType_mem x (hdegree x) hsel
  have hi := c.fresh_profile_eq_card x (hdegree x)
  have ⟨hm₀, hs₀, _⟩ := b.charge_nonneg (c.profile x) hr
  let o := (c.profile x).1
  let t := (c.profile x).2
  let i := (c.freshNeighbors x).card
  let r := c.spectatorLegCount x
  let A := matrixCharge b.bond b.physical o t * b.inputWeight i r
  let B := scalarCharge b.bond b.physical o t * b.inputWeight i 0 * b.spectatorBound o r
  let H : ℝ := ∏ v ∈ c.spectatorSites x, (haar b.bond b.physical (c.profile v).1 0 : ℝ)
  have hcert : (Real.sqrt (A : ℝ) + Real.sqrt (B : ℝ)) ^ 2 ≤ ((b.rate * b.weight (r + o) : ℚ) : ℝ) := by
    have hc := b.contact_certificate (c.profile x) hr (hi.trans_ne (Finset.card_pos.mpr hcontact).ne') r
    unfold Reference.contact at hc
    rw [hi] at hc
    exact FrontierFive.sqRootBound_real hc
  have hM : (matrixCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x true error ≤ K * (A : ℝ) := by
    push_cast [A]
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (b.childErrorSum_le c x hx true error K (fun J ↦ hchild J true))
      (Rat.cast_nonneg.mpr hm₀)
  have hH : H ≤ (b.spectatorBound o r : ℝ) := by
    dsimp only [H, o, r]
    exact_mod_cast b.spectatorHaar_product_le c x hr hmax
  have hS : (scalarCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x false error * H ≤ K * (B : ℝ) := calc
    _ ≤ (scalarCharge b.bond b.physical o t : ℝ) * (K * (b.inputWeight i 0 : ℝ)) * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (b.childErrorSum_le c x hx false error K (fun J ↦ hchild J false)) (Rat.cast_nonneg.mpr hs₀))
        (b.spectatorHaar_nonneg c x hdegree)
    _ ≤ (scalarCharge b.bond b.physical o t : ℝ) * (K * (b.inputWeight i 0 : ℝ)) * (b.spectatorBound o r : ℝ) :=
      mul_le_mul_of_nonneg_left hH (mul_nonneg (Rat.cast_nonneg.mpr hs₀)
        (mul_nonneg hK (Rat.cast_nonneg.mpr (b.inputWeight_nonneg i 0))))
    _ = _ := by push_cast [B]; ring
  refine (bounds.contact c x hne hsel hmax hcontact).trans ((Cut.sqrt_add_sq_monotone hM hS).trans ?_)
  rw [Real.sqrt_mul hK, Real.sqrt_mul hK, ← mul_add, mul_pow, Real.sq_sqrt hK,
    c.selected_card_eq_spectator_add_root x]
  exact (mul_le_mul_of_nonneg_left hcert hK).trans_eq (by push_cast; ring)

/-- All distances are controlled by the same size-independent weight sequence. -/
theorem projected_frontier_decay (b : Reference) (hdegree : ∀ v, G.degree v = 4)
    (w : V) (error : Cut G → ℝ) (bounds : LocalBounds b w error)
    (n : ℕ) (c : Cut G) (hfar : c.Far w n) :
    error c ≤ 40 * (b.weight c.selected.card : ℝ) * (b.rate : ℝ) ^ n := by
  refine Cut.distance_decay_of_deletion w error (fun c ↦ (b.weight c.selected.card : ℝ)) 40 (b.rate : ℝ)
    (by norm_num) (Rat.cast_nonneg.mpr b.rate_range.1.le) (fun c ↦ Rat.cast_nonneg.mpr (b.weight_nonneg _))
    bounds.initial bounds.empty ?_ n c hfar
  intro d x hne hsel hmax K hK hchild
  by_cases hcontact : (d.freshNeighbors x).Nonempty
  · exact b.contact_step hdegree w error bounds d x hne hsel hmax hcontact K hK hchild
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hcontact
    have hz : fresh (d.profile x) = 0 := by
      rw [d.fresh_profile_eq_card x (hdegree x), hzero, Finset.card_empty]
    have hroot := d.rootType_mem x (hdegree x) hsel
    have h := hchild ∅ true
    rw [d.child_selected_card x (d.root_not_removed x hsel) ∅ (Finset.empty_subset _) true] at h
    simp only [ite_true, Finset.card_empty, add_zero] at h
    refine (bounds.detached d x hne hsel hzero).trans ((mul_le_mul_of_nonneg_left h
      (Rat.cast_nonneg.mpr (b.charge_nonneg _ hroot).2.2)).trans ?_)
    let f := haar b.bond b.physical (d.profile x).1 (d.profile x).2
    have hcert : (f : ℝ) * (b.weight (d.spectatorLegCount x) : ℝ) ≤
        (b.rate : ℝ) * (b.weight d.selected.card : ℝ) := by
      rw [d.selected_card_eq_spectator_add_root x]
      exact_mod_cast b.detached_certificate (d.profile x) hroot hz (d.spectatorLegCount x)
    calc
      _ = K * ((f : ℝ) * (b.weight (d.spectatorLegCount x) : ℝ)) := by ring
      _ ≤ K * ((b.rate : ℝ) * (b.weight d.selected.card : ℝ)) := mul_le_mul_of_nonneg_left hcert hK
      _ = _ := by ring

end PEPSProofs.UniformFrontier

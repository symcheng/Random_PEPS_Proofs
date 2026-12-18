import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! White sites outside the local arm neighborhood have no arrivals.
Their matrix factors are exactly one, and only selected sites pay the
far-spectator scalar penalty. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- A site with no processed incident arm retains its old weight. -/
theorem terminalSum_zero_arrivals (g : ℕ → ℕ → ℚ) (s t : ℕ) :
    terminalSum g s t 0 = g s t := by
  simp [terminalSum]

theorem white_far_matrix_factor (s t : ℕ) (hCut : s + t ≤ 4) :
    terminalSum (endpointWeight false) s t 0 / endpointWeight false s t = 1 := by
  rw [terminalSum_zero_arrivals, div_self (white_endpointWeight_pos hCut).ne']

/-- The exact white Haar ratio outside the arm neighborhood is one at
an unselected site and costs at most .889 at a non-detached spectator. -/
theorem white_far_scalar_factor_le (s t : ℕ) (hCut : s + t ≤ 4)
    (hLive : 0 < s → s + t < 4) :
    terminalSum (beta false) s t 0 / endpointWeight false s t ≤
      if 0 < s then (889 / 1000 : ℚ) else 1 := by
  rw [terminalSum_zero_arrivals]
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, div_le_iff₀ (white_endpointWeight_pos hCut)]
    exact white_far_spectator_le hs (hLive hs)
  · have hZero : s = 0 := by omega
    simp [hZero, beta, endpointWeight]

/-- Collect all factors with the same remote-spectator bound into a
single power. The other contributions occur inside the local product. -/
theorem prod_le_visible_mul_far_pow {R : Type*} [Fintype R] [DecidableEq R]
    (visible selected : Finset R) (cost localCost : R → ℚ) (far : ℚ)
    (hNonneg : ∀ v, 0 ≤ cost v)
    (hVisible : ∀ v ∈ visible, cost v ≤ localCost v)
    (hFar : ∀ v ∈ selected \ visible, cost v ≤ far)
    (hElse : ∀ v, v ∉ visible → v ∉ selected → cost v ≤ 1) :
    (∏ v, cost v) ≤ (∏ v ∈ visible, localCost v) * far ^ (selected \ visible).card := by
  calc
    _ ≤ ∏ v, (if v ∈ visible then localCost v else 1) *
          (if v ∈ selected \ visible then far else 1) := by
      refine Finset.prod_le_prod₀ (fun v _ => hNonneg v) fun v _ => ?_
      by_cases hv : v ∈ visible
      · simpa [hv] using hVisible v hv
      · by_cases hs : v ∈ selected
        · simpa [hv, hs] using hFar v (Finset.mem_sdiff.mpr ⟨hs, hv⟩)
        · simpa [hv, hs] using hElse v hv hs
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
      simp only [Finset.filter_univ_mem, Finset.prod_const]

/-- Retain the actual cut profile outside the arm neighborhood. In the
unrestricted estimate a detached site can occur, so the live-site discount
is conditional on the profile as well as the absence of incident arms. -/
def recipientScalarFactor (useFar : Bool) (s t old arms d : ℕ) (extra : Bool) : ℚ :=
  if useFar && arms == 0 && d == 0 && !extra && decide (0 < s → s + t < 4) then
    if 0 < s then 889 / 1000 else 1
  else scalarFactor (decide (0 < s)) old arms d extra

theorem recipientScalarFactor_ge_terminal (useFar : Bool) {s t h arms d : ℕ}
    (extra : Bool) (hOld : h ≤ s + t) (hCap : s + t ≤ 4 - arms) :
    (terminalSum (beta false) s t d / endpointWeight false s t) *
        (if extra then endpointWeight false 1 (s + t + d) else 1) ≤
      recipientScalarFactor useFar s t h arms d extra := by
  unfold recipientScalarFactor
  by_cases h : (useFar && arms == 0 && d == 0 && !extra && decide (0 < s → s + t < 4)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hLive⟩ := h
    simpa using white_far_scalar_factor_le s t (by omega) hLive
  · rw [ite_eq_right h]
    exact scalarFactor_ge_terminal extra hOld hCap

/-- Factor out exactly the selected recipients with no incident arm.
The rest of the product uses the same maxima as the layout table. -/
theorem recipientScalarFactor_prod {R : Type*} [Fintype R] [DecidableEq R]
    (s t h arms d : R → ℕ) (extra : R → Bool)
    (hLive : ∀ v, 0 < s v → s v + t v < 4)
    (hFar : ∀ v, arms v = 0 → d v = 0 ∧ extra v = false) :
    let visible := Finset.univ.filter fun v ↦ 0 < arms v
    let selected := Finset.univ.filter fun v ↦ 0 < s v
    (∏ v, recipientScalarFactor true (s v) (t v) (h v) (arms v) (d v) (extra v)) =
      (∏ v ∈ visible, scalarFactor (decide (0 < s v)) (h v) (arms v) (d v) (extra v)) *
        (889 / 1000 : ℚ) ^ (selected \ visible).card := by
  intro visible selected
  calc
    _ = ∏ v, (if v ∈ visible then
          scalarFactor (decide (0 < s v)) (h v) (arms v) (d v) (extra v) else 1) *
          (if v ∈ selected \ visible then (889 / 1000 : ℚ) else 1) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : arms v = 0
      · obtain ⟨hd, he⟩ := hFar v hv
        simp only [recipientScalarFactor, decide_eq_true (hLive v)]
        simp [visible, selected, hv, hd, he]
      · have hp := Nat.pos_of_ne_zero hv
        simp [recipientScalarFactor, visible, hp, hv]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
      simp only [Finset.filter_univ_mem, Finset.prod_const]

end PEPSProofs.CheckerboardWhiteGeneration

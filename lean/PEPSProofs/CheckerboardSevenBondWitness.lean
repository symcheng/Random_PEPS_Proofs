import PEPSProofs.CheckerboardSevenBondTriple

/-! Every segment still needing an estimate contains a sensitive black recipient in the ball. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
variable {H B C R U W : Finset (TorusVertex L L)} {black : TorusVertex L L → Bool}
  {p q : TorusVertex L L → ℕ} {A Z a z : ℝ≥0∞} {k : ℕ} {b : CheckerboardSevenBlock}

def Encounter (black : TV → Bool) (C R H B T W : Finset TV) : Prop :=
  ∃ (U V : Finset TV) (p q : TV → ℕ) (b : CheckerboardSevenBlock) (k : ℕ),
    T ⊆ V ∧ U ⊆ W ∧ reached black R U p ∧ Pending black U p ∧ Move black U p V q b k ∧
    sensitive black H B U V b k ∧ ∃ A Z, Route black C V q A Z

theorem Encounter.shrink (h : Encounter black C R H B U W) (ht : T ⊆ U) :
    Encounter black C R H B T W := by
  obtain ⟨V, S, p, q, b, k, hu, hs⟩ := h
  exact ⟨V, S, p, q, b, k, ht.trans hu, hs⟩

theorem fits_or_encounter (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hr : Route black C T q A Z)
    (ht : Fits H B U W a z ∨ Encounter black C R H B U W) :
    Fits H B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ)) ∨ Encounter black C R H B T W := by
  rcases ht with h | h
  · by_cases hn : sensitive black H B U T b k
    · exact .inr ⟨U, T, p, q, b, k, Finset.Subset.refl _, outstanding_subset ho,
        outstanding_reached ho, hp, hm, hn, A, Z, hr⟩
    exact .inl ((nonsensitive_fits hH hp hm hn).append h)
  exact .inr (h.shrink (move_subset hm))

theorem prefix_or_encounter (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hr : Route black C U p A Z) :
    Fits H B U W a z ∨ Encounter black C R H B U W := by
  induction ho generalizing A Z with
  | empty => exact .inl (.of_cover .empty)
  | step ho hp hm _ ih =>
    exact fits_or_encounter hH ho hp hm hr (ih (.extend hp hm hr))

theorem white_terminal (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hC : C ⊆ T) (hk : 0 < k)
    (hw : whiteOutside black U W) (he : b.internalEdge ≠ 1) :
    Cover H B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  have hc := move_capacity hm hp
  cases hm with
  | @dark T p x i hx _ hi =>
    change p x ≤ 1 * (4 - (i.val + 2) - 0) at hc
    exact white_receive hH ho hw hx rfl (fun h ↦ hx (hC h)) hi hk (by omega) rfl
  | light => omega
  | pair => exact (he rfl).elim

theorem segment_conditions (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hr : Route black C T q A Z) (hs : settled C T q)
    (hn : ¬ Fits H B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ))) :
    0 < k ∧ k ≤ b.capacity ∧ T.card + 3 ≤ W.card ∧
    (whiteOutside black U W → b.internalEdge = 1) ∧ Encounter black C R H B T W := by
  have hk : 0 < k := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    obtain ⟨rfl, rfl, rfl⟩ := settled_empty ho (settled_before hp hm hs he)
    rw [one_mul, one_mul] at hn
    exact hn (.of_cover (.free hH hm he))
  refine ⟨hk, move_capacity hm hp, ?_, ?_, ?_⟩
  · by_contra! h
    exact hn (.of_cover (short_cover hH ho hp hm hk (route_subset hr) (by omega)))
  · intro hw
    by_contra he
    exact hn (.of_cover (white_terminal hH ho hp hm (route_subset hr) hk hw he))
  exact (fits_or_encounter hH ho hp hm hr (prefix_or_encounter hH ho (.extend hp hm hr))).resolve_left hn

end PEPSProofs.ReadoutBorn.CheckerboardSeven

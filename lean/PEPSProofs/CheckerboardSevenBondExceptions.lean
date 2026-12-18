import PEPSProofs.CheckerboardSevenBondShared

/-! The possible receipts left after testing the product against actual cut estimates. -/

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
open SevenDimerCertificate

theorem outside_dark_table :
    ∀ i k : Fin 3, k.val ≤ CheckerboardSevenBlock.capacity (.inl i) →
      1 * checkerboardSevenInverseEndpoint (singleBlock false i) 0 ≤
        checkerboardSevenInverseEndpoint (.inl i) k * tracedTarget (.inl i) k := by
  decide +kernel

theorem joint_pair_table :
    ∀ i j k : Fin 3, k.val ≤ (dimerBlock i j).capacity →
      let b := dimerBlock i j
      let f := checkerboardSevenInverseEndpoint b k * tracedTarget b k
      let w := checkerboardSevenInverseEndpoint (singleBlock false j) 0
      0 ≤ w ∧ 0 ≤ joinedTrace i j ∧ 0 ≤ joinedCost i j ∧
      w * joinedTrace i j ≤ f ∧
      (0 < i.val + j.val → joinedTrace i j * joinedTrace i j ≤ f) ∧
      (0 < i.val + j.val → k.val ≤ 1 → joinedCost i j * joinedTrace i j ≤ f) := by
  decide +kernel

theorem Fits.dark (hx : x ∉ T) (hi : supportDegree Γ T x = i.val + 2)
    (hc : k ≤ CheckerboardSevenBlock.capacity (.inl i)) (hk : 0 < k)
    (ho : x ∈ B → x ∉ H ∧ k ≠ 2) :
    Fits H B T (insert x T) (blackPrice i k) (tracePrice i k) := by
  have h₂ := hc.trans (transfer_cases.2 _)
  by_cases hb : x ∈ B
  · have h := (ho hb).2
    have he : k = 1 := by omega
    subst k
    change 1 ≤ 1 * (4 - (i.val + 2) - 0) at hc
    exact .of_cover (.unmeasured (fun u ↦ (ho u).1) hx hi (by omega))
  have h := outside_dark_table i ⟨k, by omega⟩ hc
  have ht : Cover H B T (insert x T) (ENNReal.ofReal ((1 : ℚ) : ℝ)) (singleCost false i) := by
    simpa only [Rat.cast_one, ENNReal.ofReal_one] using Cover.off (H := H) hb hx hi
  exact .of_rat (u := 1) (v := checkerboardSevenInverseEndpoint (singleBlock false i) 0)
    ht hc (by norm_num) h

theorem Fits.dimer (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (hc : k ≤ (dimerBlock i j).capacity)
    (ho : x ∈ B → 0 < i.val + j.val ∧ (k = 2 → x ∉ H)) :
    Fits H B T (insert x (insert v T))
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) k : ℝ))
      (ENNReal.ofReal (tracedTarget (dimerBlock i j) k : ℝ)) := by
  have h₂ := hc.trans (transfer_cases.2 _)
  obtain ⟨hw₀, ht₀, ha₀, h₁, h₃, h₄⟩ := joint_pair_table i j ⟨k, by omega⟩ hc
  by_cases hb : x ∈ B
  · by_cases hk : k = 2
    · exact .of_rat (.tracedPair hx hv ha hw hi hj (fun h ↦ (ho h).2 hk)) hc ht₀ (h₃ (ho hb).1)
    exact .of_rat (u := joinedCost i j) (.pair hx hv ha hw hi hj) hc ha₀ (h₄ (ho hb).1 (by dsimp; omega))
  exact .of_rat (u := checkerboardSevenInverseEndpoint (singleBlock false j) 0)
    (.offPair hx hv ha hw hi hj hb) hc hw₀ h₁

/-- A positive receipt still capable of forcing a transfer estimate.
In a pair with only one earlier neighbor at each end we keep both counts. -/
def sensitive (black : TV → Bool) (H B U T : Finset TV) (b : CheckerboardSevenBlock)
    (k : ℕ) : Prop :=
  0 < k ∧ ∃ x ∈ U, x ∉ T ∧ black x = true ∧ x ∈ B ∧
    match b with
    | .inl _ => x ∈ H ∨ k = 2
    | .inr (.inl _) => False
    | .inr (.inr (i, j)) => i.val + j.val = 0 ∨ (k = 2 ∧ x ∈ H)

theorem nonsensitive_fits (hH : ∀ w ∈ H, black w = true) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hn : ¬ sensitive black H B U T b k) :
    Fits H B T U (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  by_cases hk : 0 < k
  · have hc := move_capacity hm hp
    cases hm with
    | @dark T p x i hx hb hi =>
      refine .dark hx hi hc hk ?_
      intro h
      refine not_or.mp ?_
      exact fun hh ↦ hn ⟨hk, x, Finset.mem_insert_self _ _, hx, hb, h, hh⟩
    | light => omega
    | @pair T p x v w i j hx hv ha hb hl hi hj _ _ _ =>
      have hw : v ∉ H := fun h ↦ Bool.false_ne_true (hl.symm.trans (hH v h))
      refine .dimer hx hv ha hw hi hj hc ?_
      intro h
      have hz : ¬ (i.val + j.val = 0 ∨ (p x = 2 ∧ x ∈ H)) :=
        fun hh ↦ hn ⟨hk, x, Finset.mem_insert_self _ _, hx, hb, h, hh⟩
      exact ⟨Nat.pos_of_ne_zero (not_or.mp hz).1, fun he hm ↦ hz (.inr ⟨he, hm⟩)⟩
  exact .of_cover (.free hH hm (Nat.eq_zero_of_not_pos hk))

end PEPSProofs.ReadoutBorn.CheckerboardSeven

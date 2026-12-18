import PEPSProofs.CheckerboardSevenBondShort

/-! Arbitrarily many white singletons above one recipient. Commute past non-neighbors. -/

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

def whiteOutside (black : TV → Bool) (U W : Finset TV) : Prop :=
  ∀ u ∈ W, u ∉ U → black u = false

theorem white_step
    (hw : whiteOutside black T W) (hm : Move black U p T q b k) :
    whiteOutside black U W := by
  intro u hu hn
  exact hw u hu (fun h ↦ hn (move_subset hm h))

theorem white_sender (ho : Outstanding black C R W U p a z) (hw : whiteOutside black T W)
    (hm : Move black U p T q b k) :
    ∃ (v w : TV) (j : Fin 3), U = insert v T ∧ q = sendTo p w ∧ b = .inr (.inl j) ∧ k = 0 ∧
      v ∉ T ∧ black v = false ∧ supportDegree Γ T v = j.val + 2 ∧ (Γ).Adj v w := by
  have h : ∀ x ∈ U, x ∉ T → black x ≠ true := by
    intro u hu hn
    exact (hw u (outstanding_subset ho hu) hn) ▸ Bool.false_ne_true
  cases hm with
  | dark hx hb _ | pair hx _ _ hb _ _ _ _ _ _ =>
    exact (h _ (Finset.mem_insert_self _ _) hx hb).elim
  | light hv hl hj _ ha _ => exact ⟨_, _, _, rfl, rfl, rfl, rfl, hv, hl, hj, ha⟩

theorem white_cover (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hw : whiteOutside black U W) :
    Cover H B U W a z := by
  induction ho with
  | empty => exact .empty
  | step ho _ hm _ ih =>
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := white_sender ho hw hm
    exact .append (.free hH hm hk) (ih (white_step hw hm))

theorem white_receive (hH : ∀ w ∈ H, black w = true) (ho : Outstanding black C R W U p a z)
    (hw : whiteOutside black U W) (hx : x ∉ T) (he : U = insert x T)
    (hn : x ∉ C) (hi : supportDegree Γ T x = i.val + 2)
    (hk : 0 < k) (hc : k + i.val ≤ 2) (hp : p x = k) :
    Cover H B T W (a * blackPrice i k) (z * tracePrice i k) := by
  induction ho generalizing T with
  | empty hs =>
    exact (Nat.ne_of_gt hk (hp.symm.trans (hs x (he.symm ▸ Finset.mem_insert_self _ _) hn))).elim
  | step ho _ hm _ ih =>
    have hw' := white_step hw hm
    obtain ⟨v, w, j, rfl, rfl, rfl, rfl, hv, hl, hj, ha⟩ := white_sender ho hw hm
    rcases he with rfl
    have hH' : v ∉ H := fun h ↦ Bool.false_ne_true (hl.symm.trans (hH v h))
    by_cases h : (Γ).Adj v x
    · rw [mul_assoc, mul_assoc]
      exact .append (.receive hx hv h hH' hi hj hk hc) (white_cover hH ho hw')
    have hwx : w ≠ x := by rintro rfl; exact h ha
    have hv' : v ∉ T := fun u ↦ hv (Finset.mem_insert_of_mem u)
    have hvx : v ≠ x := by rintro rfl; exact hv (Finset.mem_insert_self _ _)
    have hi' : supportDegree Γ (insert v T) x = i.val + 2 := by
      rw [deg_add hv', ite_eq_right h, add_zero, hi]
    have hj' : supportDegree Γ T v = j.val + 2 := by
      have hh : ¬ (Γ).Adj x v := fun hu ↦ h hu.symm
      rwa [deg_add hx, ite_eq_right hh, add_zero] at hj
    rw [sendTo, ite_eq_right hwx, add_zero] at hp
    have h₁ := ih hw' (show x ∉ insert v T by simp [hvx.symm, hx]) (Finset.insert_comm _ _ _) hi' hp
    rw [mul_right_comm, mul_right_comm (b := ENNReal.ofReal (tracedTarget (.inr (.inl j)) 0 : ℝ))]
    exact .append (.single hv' hj' (d := false) (fun h ↦ (hH' h).elim)) h₁

end PEPSProofs.ReadoutBorn.CheckerboardSeven

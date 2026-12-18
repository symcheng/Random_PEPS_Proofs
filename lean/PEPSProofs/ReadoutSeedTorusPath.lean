import TNLean.PEPS.TorusLatticeGraph
import Mathlib.Tactic.LinearCombination

/-! Three connected vertices on a torus of side at least four induce a
path. A three-step closed walk is impossible in this side-length range. -/

open TNLean.PEPS

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private theorem seedTorusStep {a b : TorusVertex L L} (h : (torusGraph L L).Adj a b) :
    ∃ s t : ℤ, (s = 1 ∧ t = 0 ∨ s = -1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 0 ∧ t = -1) ∧
      (s : ZMod L) = b.1 - a.1 ∧ (t : ZMod L) = b.2 - a.2 := by
  rw [torusGraph_adj] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact ⟨1, 0, by omega, by push_cast; linear_combination hx, by push_cast; linear_combination hy⟩
  · exact ⟨-1, 0, by omega, by push_cast; linear_combination -hx, by push_cast; linear_combination hy⟩
  · exact ⟨0, 1, by omega, by push_cast; linear_combination hx, by push_cast; linear_combination hy⟩
  · exact ⟨0, -1, by omega, by push_cast; linear_combination hx, by push_cast; linear_combination -hy⟩

omit [NeZero L] [Fact (1 < L)] in
private theorem seedTorus_no_short_wrap (hL : 4 ≤ L) (n : ℤ) (hn : n.natAbs ≤ 3)
    (h : (n : ZMod L) = 0) : n = 0 := by
  have hdiv := (CharP.intCast_eq_zero_iff (ZMod L) L n).mp h
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simp; omega)

theorem seedTorus_third_endpoint_not_adj (hL : 4 ≤ L) {a b c : TorusVertex L L}
    (hab : (torusGraph L L).Adj a b) (hbc : (torusGraph L L).Adj b c) :
    ¬ (torusGraph L L).Adj c a := by
  intro hca
  obtain ⟨s₁, t₁, h₁, hs₁, ht₁⟩ := seedTorusStep hab
  obtain ⟨s₂, t₂, h₂, hs₂, ht₂⟩ := seedTorusStep hbc
  obtain ⟨s₃, t₃, h₃, hs₃, ht₃⟩ := seedTorusStep hca
  have hs_bound (s t : ℤ)
      (h : s = 1 ∧ t = 0 ∨ s = -1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 0 ∧ t = -1) :
      -1 ≤ s ∧ s ≤ 1 ∧ -1 ≤ t ∧ t ≤ 1 := by omega
  have ht_sign (s t : ℤ)
      (h : s = 1 ∧ t = 0 ∨ s = -1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 0 ∧ t = -1) :
      s + t = 1 ∨ s + t = -1 := by omega
  have hb₁ := hs_bound s₁ t₁ h₁
  have hb₂ := hs_bound s₂ t₂ h₂
  have hb₃ := hs_bound s₃ t₃ h₃
  have hs : s₁ + s₂ + s₃ = 0 := seedTorus_no_short_wrap hL _ (by omega) (by
    push_cast
    linear_combination hs₁ + hs₂ + hs₃)
  have ht : t₁ + t₂ + t₃ = 0 := seedTorus_no_short_wrap hL _ (by omega) (by
    push_cast
    linear_combination ht₁ + ht₂ + ht₃)
  have hp₁ := ht_sign s₁ t₁ h₁
  have hp₂ := ht_sign s₂ t₂ h₂
  have hp₃ := ht_sign s₃ t₃ h₃
  omega

end PEPSProofs.ReadoutBorn

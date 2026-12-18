import PEPSProofs.LowCornerStepActive
import PEPSProofs.LowCornerStepInactive
import PEPSProofs.LowCornerReadout

/-! Reduction of the full Gaussian sector estimate to active contact
deletion. Common inactive vertices can be removed first. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

private theorem unchanged_far {c : Cut G} {x w : V} {t : ℕ}
    (hf : c.Far w t) : (c.child x ∅ true).Far w t := by
  intro e he
  have h : e ∈ c.selected := by
    simp [Cut.child, Cut.eraseRoot] at he
    exact he.1
  exact hf e h

private theorem remaining_drop {c : Cut G} {x : V} (hx : x ∉ c.removed) :
    (c.child x ∅ true).removedᶜ.card < c.removedᶜ.card := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro y hy
    exact Finset.mem_compl.mpr fun h ↦
      (Finset.mem_compl.mp hy) (Finset.mem_insert_of_mem h)
  · intro h
    exact (Finset.mem_compl.mp (h (Finset.mem_compl.mpr hx))) (Finset.mem_insert_self _ _)

private theorem saturate [NeZero D] (hp : 1 < p) (U : Finset V) (w : V) (t : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ d : Cut G, d.Far w t → activeError D p U w d ≤ K)
    (c : Cut G) (hf : c.Far w t) :
    c.gaussianErrorMean (D := D) (p := p) U (insert w U) ≤ K := by
  generalize hn : c.removedᶜ.card = n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hs : Saturated U w c
    · simpa only [activeError, ite_eq_left hs] using bound c hf
    obtain ⟨x,hx,hout⟩ := Finset.not_subset.mp hs
    have hu' : x ∉ insert w U := Finset.mem_compl.mp hx
    have hu : x ∉ U := fun h ↦ hu' (Finset.mem_insert_of_mem h)
    by_cases hsel : x ∈ sites c
    · rw [c.gaussianErrorMean_of_common_inactive hp x U _ (mem_sites.mp hsel) hu hu']
      exact hK
    · rw [inactive_mean_eq hp hout hsel _ _ hu hu']
      exact ih _ ((remaining_drop hout).trans_eq hn) _ (unchanged_far hf) rfl

/-- For the actual Gaussian errors, only active contact estimates away
from the changed site remain to be proved. Both the selected endpoints
and all the fresh neighbors are active in each comparison. -/
theorem sector_of_contact {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (dims : Pair D p)
    (hcontact : ∀ (U : Finset (TorusVertex L L)) (w : TorusVertex L L)
      (c : Cut (torusGraph L L)) (x : TorusVertex L L),
      w ∉ U → c.Far w 2 → 0 < (c.profile x).1 → (c.freshNeighbors x).Nonempty →
      c.selected.image Prod.fst ⊆ U → c.freshNeighbors x ⊆ U → ActiveContact D p U w c x) :
    SectorDecay L D p := by
  intro U w t c hw hf
  obtain ⟨hD, _, hp, _⟩ := dims.bounds
  let _ : NeZero D := ⟨by omega⟩
  have hr : 0 ≤ (rate : ℝ) := by norm_num [rate]
  have hlocal := active_bounds torus_grid dims (fun d x ↦ hcontact U w d x hw)
  exact saturate hp U w t (by positivity) (projected_frontier_decay dims w _ hlocal t) c hf

end PEPSProofs.LowCorner

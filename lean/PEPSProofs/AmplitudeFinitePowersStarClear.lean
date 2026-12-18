import PEPSProofs.AmplitudeFinitePowersJumps

/-! Eliminate uniform stars until every remaining color change has a nontrivial neighborhood. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Type*} [Fintype C] [DecidableEq C] {S : Finset V} {σ τ : V → C} {v : V} {c : C}

/-- All neighbors share one color distinct from the center. -/
def UniformStar (G : SimpleGraph V) (τ : V → C) (v : V) (c : C) : Prop :=
  τ v ≠ c ∧ (∃ w, G.Adj v w) ∧ ∀ w, G.Adj v w → τ w = c

/-- The edited sites have only unedited neighbors, in the new color. -/
def Cleared (G : SimpleGraph V) (S : Finset V) (σ τ : V → C) : Prop :=
  ∀ v, σ v ≠ τ v → v ∈ S ∧ ∀ w, G.Adj v w → σ w = τ w ∧ τ w = τ v

omit [Fintype V] [DecidableRel G.Adj] [Fintype C] [DecidableEq C] in
theorem Cleared.edit (h : Cleared G S σ τ) (hv : v ∈ S) (hc : UniformStar G τ v c) :
    Cleared G S σ (Function.update τ v c) := by
  intro x hx
  by_cases he : x = v
  · subst x
    refine ⟨hv, fun w hw ↦ ?_⟩
    rw [Function.update_self, Function.update_of_ne hw.ne.symm]
    refine ⟨?_, hc.2.2 w hw⟩
    by_contra hn
    exact hc.1 (((h w hn).2 v hw.symm).2.trans (hc.2.2 w hw))
  · rw [Function.update_of_ne he] at hx
    obtain ⟨hs, hh⟩ := h x hx
    refine ⟨hs, fun w hw ↦ ?_⟩
    have hn : w ≠ v := by
      rintro rfl
      exact hc.1 ((hh _ hw).2.trans (hc.2.2 x hw.symm))
    rw [Function.update_of_ne he, Function.update_of_ne hn]
    exact hh w hw

omit [Fintype C] in
theorem UniformStar.fewer (hc : UniformStar G τ v c) :
    jumps G (Function.update τ v c) ⊂ jumps G τ := by
  have he (x y : V) (h : G.Adj x y) :
      Function.update τ v c x ≠ Function.update τ v c y ↔
        τ x ≠ τ y ∧ x ≠ v ∧ y ≠ v := by
    by_cases hx : x = v
    · subst x
      simp [Function.update_of_ne h.ne.symm, hc.2.2 y h]
    by_cases hy : y = v
    · subst y
      simp [Function.update_of_ne hx, hc.2.2 x h.symm]
    simp [hx, hy]
  constructor
  · intro e h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((he _ _ e.property.2).mp
      (Finset.mem_filter.mp h).2).1⟩
  obtain ⟨w, hw⟩ := hc.2.1
  intro hs
  have hm : Edge.ofAdj hw ∈ jumps G τ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Edge.ofAdj_endpoints hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hc.2.2 w hw]; exact hc.1
    · rw [ha, hb, hc.2.2 w hw]; exact hc.1.symm
  have hn := ((he _ _ (Edge.ofAdj hw).property.2).mp (Finset.mem_filter.mp (hs hm)).2).2
  rcases Edge.ofAdj_endpoints hw with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact hn.1 ha
  · exact hn.2 hb

def NoStars (G : SimpleGraph V) (S : Finset V) (τ : V → C) : Prop :=
  ∀ v ∈ S, ∀ c, ¬ UniformStar G τ v c

theorem clear_exists (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (σ : V → C) :
    ∃ τ, Cleared G S σ τ ∧ NoStars G S τ := by
  classical
  let T := Finset.univ.filter (Cleared G S σ)
  have h : σ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ he ↦ (he rfl).elim⟩
  obtain ⟨τ, ht, hm⟩ := Finset.exists_min_image T (fun ρ ↦ (jumps G ρ).card) ⟨σ, h⟩
  have hc := (Finset.mem_filter.mp ht).2
  refine ⟨τ, hc, fun v hv c hs ↦ ?_⟩
  have hu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.edit hv hs⟩
  exact (Finset.card_lt_card hs.fewer).not_ge (hm _ hu)

omit [DecidableRel G.Adj] in
theorem Cleared.pinned (hc : Cleared G S σ τ) (hp : σ ∈ pinned S c) :
    τ ∈ pinned S c := by
  refine mem_pinned.mpr fun v hv ↦ ?_
  exact (not_ne_iff.mp (fun h ↦ hv (hc v h).1)).symm.trans (mem_pinned.mp hp v hv)

end PEPSProofs.AmplitudeFinitePowers

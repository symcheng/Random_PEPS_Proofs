import PEPSProofs.AmplitudeFinitePowersQuarticEnergy

/-! Counting finite colorings pinned outside a region by the edges on which colors differ. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V C : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype C] [DecidableEq C] {c : C} {S : Finset V} {σ τ : V → C}

def jumps (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → C) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ σ e.val.1 ≠ σ e.val.2

def pinned (S : Finset V) (c : C) : Finset (V → C) := by
  classical
  exact Finset.univ.filter fun σ ↦ ∀ v ∉ S, σ v = c

theorem mem_pinned : σ ∈ pinned S c ↔ ∀ v ∉ S, σ v = c := by
  classical
  simp [pinned]

def jumpLabels (F : Finset (Edge G)) (σ : V → C) (e : F) : C × C :=
  (σ e.val.val.1, σ e.val.val.2)

theorem jump_inj (hc : G.Preconnected) {w : V} (hw : w ∉ S) (F : Finset (Edge G)) :
    Set.InjOn (jumpLabels (C := C) F)
      (↑((pinned S c).filter fun σ ↦ jumps G σ = F) : Set (V → C)) := by
  intro σ hσ τ hτ he
  obtain ⟨hs, es⟩ := Finset.mem_filter.mp hσ
  obtain ⟨ht, et⟩ := Finset.mem_filter.mp hτ
  have hb (e : Edge G) : (σ e.val.1 = τ e.val.1) ↔ (σ e.val.2 = τ e.val.2) := by
    by_cases hf : e ∈ F
    · have hl := Prod.mk.inj (show (σ e.val.1, σ e.val.2) = (τ e.val.1, τ e.val.2)
        from congrFun he ⟨e, hf⟩)
      exact iff_of_true hl.1 hl.2
    have h₁ : σ e.val.1 = σ e.val.2 := by
      simpa [← es, jumps] using hf
    have h₂ : τ e.val.1 = τ e.val.2 := by
      simpa [← et, jumps] using hf
    rw [h₁, h₂]
  funext v
  by_contra hv
  have pin : σ w = τ w := (mem_pinned.mp hs w hw).trans (mem_pinned.mp ht w hw).symm
  obtain ⟨p⟩ := hc w v
  obtain ⟨d, _, hd, ho⟩ := p.exists_boundary_dart {u | σ u = τ u} pin hv
  have hn := hb (Edge.ofAdj d.adj)
  rcases Edge.ofAdj_endpoints d.adj with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;> rw [ha, hb'] at hn
  · exact ho (hn.mp hd)
  · exact ho (hn.mpr hd)

theorem jump_card (hc : G.Preconnected) {w : V} (hw : w ∉ S) (F : Finset (Edge G)) (c : C) :
    ((pinned S c).filter fun σ ↦ jumps G σ = F).card ≤
      (Fintype.card C * Fintype.card C) ^ F.card := by
  rw [← Finset.card_image_of_injOn (jump_inj hc hw F)]
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod] using
    (Finset.card_le_univ (((pinned S c).filter fun σ ↦ jumps G σ = F).image (jumpLabels F)))

theorem jump_sum (hc : G.Preconnected) {w : V} (hw : w ∉ S) (c : C) {q : ℝ} (hq : 0 ≤ q) :
    (∑ σ ∈ pinned S c, q ^ (jumps G σ).card) ≤
      ∑ F ∈ (pinned S c).image (jumps G),
        ((Fintype.card C * Fintype.card C : ℝ) * q) ^ F.card := by
  have hm : ∀ σ ∈ pinned S c, jumps G σ ∈ (pinned S c).image (jumps G) :=
    fun _ h ↦ Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_le_sum fun F _ ↦ ?_
  rw [mul_pow]
  calc
    _ = ∑ _ ∈ (pinned S c).filter (fun σ ↦ jumps G σ = F), q ^ F.card :=
      Finset.sum_congr rfl fun σ hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast jump_card hc hw F c) (by positivity)

omit [Fintype C] in
theorem jump_cut {e : Edge G} (he : e ∈ jumps G σ) :
    ∃ A, e ∈ wickBoundaryEdges G A ∧ wickBoundaryEdges G A ⊆ jumps G σ := by
  let A := Finset.univ.filter fun v ↦ σ e.val.1 = σ v
  have hn := (Finset.mem_filter.mp he).2
  refine ⟨A, by simp [A, wickBoundaryEdges, hn], ?_⟩
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro heq
  simp [A, wickBoundaryEdges, heq] at hf

end PEPSProofs.AmplitudeFinitePowers

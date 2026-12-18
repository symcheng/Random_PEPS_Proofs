import PEPSProofs.AmplitudeFinitePowersStarSum

/-! Each remaining jump has at least six local jumps, including when both endpoints are isolated colors. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S : Finset (TorusVertex L L)}

theorem neighbor_away (u v w : TV) :
    ∃ x, (TG).Adj u x ∧ x ∉ ({v, w} : Finset TV) := by
  by_contra! h
  have hs : (TG).neighborFinset u ⊆ ({v, w} : Finset TV) :=
    fun x hx ↦ h x ((TG).mem_neighborFinset _ _ |>.mp hx)
  have hc := Finset.card_le_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree, torus_degree_four] at hc
  have hb := Finset.card_insert_le v ({w} : Finset TV)
  rw [Finset.card_singleton] at hb
  omega

omit [Fact (2 < L)] in
theorem cut_by_color (p : WickSpin → Prop) [DecidablePred p] (σ : TV → WickSpin) :
    wickBoundaryEdges TG (Finset.univ.filter fun x ↦ p (σ x)) ⊆ jumps TG σ := by
  intro e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
  simp [wickBoundaryEdges, h] at he

theorem pair_cut {X : Type*} [Fintype X] [LinearOrder X]
    {H : SimpleGraph X} [DecidableRel H.Adj] {v w : X} {σ : X → WickSpin} :
    (∀ x, H.Adj v x → σ x ≠ σ v) → (∀ y, H.Adj w y → σ y ≠ σ w) →
    wickBoundaryEdges H {v, w} ⊆ jumps H σ := by
  intro hv hw e he
  have h (x y : X) (ha : H.Adj x y) (hx : x ∈ ({v, w} : Finset X)) : σ x ≠ σ y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hv _ ha).symm
    · exact (hw _ ha).symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp he).2 with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact h _ _ e.property.2 hx
  · exact (h _ _ e.property.2.symm hy).symm

theorem six_jumps (hL : 7 ≤ L) {σ : TV → WickSpin} {v w : TV} (h : (TG).Adj v w)
    (he : σ v ≠ σ w) (hv : ¬ UniformStar TG σ v (σ w)) (hw : ¬ UniformStar TG σ w (σ v)) :
    6 ≤ (jumps TG σ ∩ nearby 3 v).card := by
  have hcut {A : Finset TV} (hc : wickBoundaryEdges TG A ⊆ jumps TG σ)
      (hm : v ∈ A) (hn : w ∉ A)
      {x y : TV} (hx : (TG).Adj v x) (hy : (TG).Adj w y) (ha : x ∈ A) (hb : y ∉ A) :=
    (six_edges hL h hx hy hm hn ha hb).trans
      (Finset.card_le_card (Finset.inter_subset_inter hc le_rfl))
  by_cases hx : ∃ x, (TG).Adj v x ∧ σ x = σ v
  · obtain ⟨x, hx, ha⟩ := hx
    obtain ⟨y, hy, hb⟩ := show ∃ y, (TG).Adj w y ∧ σ y ≠ σ v by
      by_contra! hn
      exact hw ⟨he.symm, ⟨v, h.symm⟩, hn⟩
    exact hcut (cut_by_color (· = σ v) σ) (by simp) (by simp [he.symm]) hx hy (by simp [ha])
      (by simp [hb])
  by_cases hy : ∃ y, (TG).Adj w y ∧ σ y = σ w
  · obtain ⟨y, hy, hb⟩ := hy
    obtain ⟨x, hx, ha⟩ := show ∃ x, (TG).Adj v x ∧ σ x ≠ σ w by
      by_contra! hn
      exact hv ⟨he, ⟨w, h⟩, hn⟩
    exact hcut (cut_by_color (· ≠ σ w) σ) (by simp [he]) (by simp) hx hy (by simp [ha])
      (by simp [hb])
  push Not at hx hy
  obtain ⟨x, h₁, h₂⟩ := neighbor_away v v w
  obtain ⟨y, h₃, h₄⟩ := neighbor_away x v w
  exact (six_edges hL h₁ h h₃ (by simp : v ∈ ({v, w} : Finset TV)) h₂ (by simp) h₄).trans
    (Finset.card_le_card (Finset.inter_subset_inter (pair_cut hx hy) le_rfl))

def PairedExterior {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∉ S, ∃ w ∉ S, G.Adj v w

omit [Fact (2 < L)] in
theorem no_exterior_star (hp : PairedExterior TG S) {σ : TV → WickSpin}
    (hs : σ ∈ reduced TG S) (v : TV) (c : WickSpin) : ¬ UniformStar TG σ v c := by
  by_cases hv : v ∈ S
  · exact (mem_reduced.mp hs).2 v hv c
  obtain ⟨w, hw, h⟩ := hp v hv
  have hpin := mem_pinned.mp (mem_reduced.mp hs).1
  exact fun hc ↦ hc.1 (((hpin v hv).trans (hpin w hw).symm).trans (hc.2.2 w h))

omit [Fact (2 < L)] in
theorem nearby_triple {v w : TV} (h : ¬Disjoint (nearby 3 v) (nearby 3 w)) :
    nearby 3 v ⊆ nearby 9 w := by
  exact nearby_enlarge h

open ManyBody (Edge)

theorem packed_jumps {T : Finset (TV → WickSpin)}
    (hp : PairedExterior TG S) (ht : T ⊆ reduced TG S)
    (hL : 7 ≤ L) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ F ∈ T.image (jumps TG), q ^ F.card) ≤
      Real.exp (4 * S.card * ((2 : ℝ) ^ 1444 * q ^ 6)) := by
  let near := fun e : Edge TG ↦ nearby 3 e.val.1
  let far := fun e : Edge TG ↦ nearby 9 e.val.1
  refine (packing_sum (small := near) (large := far) (k := 6) (m := 1444)
    _ (touching S) ?_ ?_ (fun _ _ ↦ nearby_triple) ?_ ?_ hq hu).trans ?_
  · intro F hf
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hf
    exact jumps_touching (mem_reduced.mp (ht hσ)).1
  · intro e
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩
    · simp [inOffsetBox]
    · simp [torusOffset]
  · intro e
    refine (nearby_card_le e.val.1 9).trans ?_
    norm_num [integerOffsetBox, Int.card_Icc]
  · intro F hf e he
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hf
    have hn := no_exterior_star hp (ht hσ)
    exact six_jumps hL e.property.2 (Finset.mem_filter.mp he).2 (hn _ _) (hn _ _)
  · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast touching_card S

end PEPSProofs.AmplitudeFinitePowers

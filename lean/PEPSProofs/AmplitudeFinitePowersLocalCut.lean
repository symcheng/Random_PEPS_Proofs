import PEPSProofs.AmplitudeFinitePowersDetours
import PEPSProofs.AmplitudeFinitePowersGridEnergy

/-! Each boundary edge lies in a bounded neighborhood containing at least four boundary edges. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
open ReadoutBorn.CheckerboardStar

def box (r : ℕ) (v : TV) := (integerOffsetBox r).image (torusOffset v)

def nearby (r : ℕ) (v : TV) : Finset (Edge TG) :=
  Finset.univ.filter fun e ↦ e.val.1 ∈ box r v

/-- The ordered endpoints give a unique route number even when a
detour traverses an edge against the ambient vertex ordering. -/
def Tagged (v : TV) (k i : Fin 4) (e : Edge TG) : Prop :=
  ∃ p q, inOffsetBox 2 p ∧ inOffsetBox 2 q ∧
    starTorusChart v k p = e.val.1 ∧ starTorusChart v k q = e.val.2 ∧ routeTag p q = i

omit [Fact (2 < L)] in
theorem Tagged.unique {v : TV} {i j k : Fin 4} {e : Edge TG} (hL : 7 ≤ L)
    (hi : Tagged v k i e) (hj : Tagged v k j e) : i = j := by
  obtain ⟨p, q, hp, hq, ep, eq, rfl⟩ := hi
  obtain ⟨a, b, ha, hb, ea, eb, rfl⟩ := hj
  have inj := starTorusChart_injOn (r := 2) (by omega : 2 * 2 < L) v k
  rw [inj hp ha (ep.trans ea.symm), inj hq hb (eq.trans eb.symm)]

omit [Fact (2 < L)] in
theorem Tagged.near {v : TV} {i k : Fin 4} {e : Edge TG}
    (ht : Tagged v k i e) : e ∈ nearby 2 v := by
  obtain ⟨p, _, hp, _, ep, _, _⟩ := ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
    ⟨starQuarterTurn k p, mem_integerOffsetBox.mpr ((starQuarterTurn_inOffsetBox k 2 p).mpr hp), ep⟩⟩

omit [Fact (2 < L)] in
theorem route_edge {v : TV} {k : Fin 4} {A : Finset TV} (hL : 7 ≤ L)
    (h : ¬(starTorusChart v k 0 ∈ A ↔ starTorusChart v k (starSpoke 0) ∈ A)) (i : Fin 4) :
    ∃ e ∈ wickBoundaryEdges TG A, Tagged v k i e := by
  obtain ⟨j, hj⟩ := route_change (fun p ↦ starTorusChart v k p ∈ A) h i
  have hp := route_box i j.castSucc
  have hq := route_box i j.succ
  have hq' : inOffsetBox (2 + 1) (route i j.succ) := by
    unfold inOffsetBox at *
    omega
  have ha := (starTorusChart_adj_iff (r := 2) hL v k hp hq').mpr (route_adj i j)
  refine ⟨Edge.ofAdj ha, ?_, ?_⟩
  · rcases Edge.ofAdj_endpoints ha with ⟨he, hf⟩ | ⟨he, hf⟩ <;>
      simp only [wickBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, he, hf] <;> tauto
  · rcases Edge.ofAdj_endpoints ha with ⟨he, hf⟩ | ⟨he, hf⟩
    · exact ⟨_, _, hp, hq, he.symm, hf.symm, (route_tag i j).1⟩
    · exact ⟨_, _, hq, hp, he.symm, hf.symm, (route_tag i j).2⟩

omit [Fact (2 < L)] in
theorem four_edges (hL : 7 ≤ L) {A : Finset TV} {e : Edge TG} (he : e ∈ wickBoundaryEdges TG A) :
    4 ≤ (wickBoundaryEdges TG A ∩ nearby 2 e.val.1).card := by
  have ha := ((TG).mem_neighborFinset e.val.1 e.val.2).mpr e.property.2
  rw [starTorus_neighborFinset (by omega : 3 ≤ L)] at ha
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha
  have hh : ¬(starTorusChart e.val.1 k 0 ∈ A ↔ starTorusChart e.val.1 k (starSpoke 0) ∈ A) := by
    rw [starTorusChart_zero, starTorusChart, starQuarterTurn_spoke, add_zero, hk]
    have hx := (Finset.mem_filter.mp he).2
    tauto
  choose f hf ht using route_edge hL hh
  have hi : Function.Injective f := by
    intro i j hij
    exact (ht i).unique hL (hij.symm ▸ ht j)
  have hs : Finset.univ.image f ⊆ wickBoundaryEdges TG A ∩ nearby 2 e.val.1 := by
    intro a h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_inter.mpr ⟨hf i, (ht i).near⟩
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    using Finset.card_le_card hs

omit [Fact (2 < L)] in
theorem nearby_center (e : Edge TG) : e ∈ nearby 2 e.val.1 := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩
  · simp [inOffsetBox]
  · simp [torusOffset]

omit [Fact (2 < L)] in
theorem nearby_enlarge {r : ℕ} {v w : TV} (h : ¬Disjoint (nearby r v) (nearby r w)) :
    nearby r v ⊆ nearby (3 * r) w := by
  obtain ⟨e, he, hf⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
  obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).2
  intro f hg
  obtain ⟨c, hc, ec⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨b - a + c, ?_, ?_⟩⟩
  · simp only [mem_integerOffsetBox, inOffsetBox, abs_le, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at *
    omega
  · have heq := eb.trans ea.symm
    rw [← ec]
    apply Prod.ext
    · have h₁ := congrArg Prod.fst heq
      simp only [torusOffset, Prod.fst_add, Prod.fst_sub, Int.cast_add, Int.cast_sub] at h₁ ⊢
      rw [← add_assoc, ← add_sub_assoc, h₁, add_sub_cancel_right]
    · have h₂ := congrArg Prod.snd heq
      simp only [torusOffset, Prod.snd_add, Prod.snd_sub, Int.cast_add, Int.cast_sub] at h₂ ⊢
      rw [← add_assoc, ← add_sub_assoc, h₂, add_sub_cancel_right]

omit [Fact (2 < L)] in
theorem nearby_double {v w : TV} (h : ¬Disjoint (nearby 2 v) (nearby 2 w)) :
    nearby 2 v ⊆ nearby 6 w := by
  exact nearby_enlarge h

theorem nearby_card_le (v : TV) (r : ℕ) :
    (nearby r v).card ≤ 4 * (integerOffsetBox r).card := by
  have hs : nearby r v ⊆ touching (box r v) := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨e.val.1, (Finset.mem_filter.mp he).2,
      Finset.mem_image.mpr ⟨⟨e, Or.inl rfl⟩, Finset.mem_univ _, rfl⟩⟩
  exact ((Finset.card_le_card hs).trans (touching_card _)).trans
    (Nat.mul_le_mul_left 4 Finset.card_image_le)

theorem nearby_card (v : TV) : (nearby 6 v).card ≤ 676 := by
  have hc : (integerOffsetBox 6).card = 169 := by
    norm_num [integerOffsetBox, Int.card_Icc]
  exact (nearby_card_le v 6).trans_eq (by rw [hc])

end PEPSProofs.AmplitudeFinitePowers

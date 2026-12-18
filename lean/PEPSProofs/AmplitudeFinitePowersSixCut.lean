import PEPSProofs.AmplitudeFinitePowersFans
import PEPSProofs.CheckerboardStarPlanarCheck

/-! Six different local crossing edges when neither endpoint is isolated in its color. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
open ReadoutBorn.CheckerboardStar

def SixMark (v : TV) (k : Fin 4) (a b : Fin 3) (i : Fin 6) (e : Edge TG) : Prop :=
  ∃ p q, inOffsetBox 3 p ∧ inOffsetBox 3 q ∧
    starTorusChart v k p = e.val.1 ∧ starTorusChart v k q = e.val.2 ∧
    sixTag a b p q = i.val - (2 : ℤ)

variable {i j : Fin 6} {a b : Fin 3} {k : Fin 4}
variable {v w : TorusVertex L L} {A : Finset (TorusVertex L L)}
variable {e : Edge (torusGraph L L)}

theorem SixMark.unique (hL : 7 ≤ L) (hi : SixMark v k a b i e)
    (hj : SixMark v k a b j e) : i = j := by
  obtain ⟨p, q, hp, hq, ep, eq, hi⟩ := hi
  obtain ⟨r, s, hr, hs, er, es, hj⟩ := hj
  have inj := starTorusChart_injOn (r := 3) (by omega : 2 * 3 < L) v k
  rw [inj hp hr (ep.trans er.symm), inj hq hs (eq.trans es.symm)] at hi
  omega

theorem SixMark.near (ht : SixMark v k a b i e) : e ∈ nearby 3 v := by
  obtain ⟨p, _, hp, _, ep, _, _⟩ := ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
    ⟨starQuarterTurn k p, mem_integerOffsetBox.mpr ((starQuarterTurn_inOffsetBox k 3 p).mpr hp), ep⟩⟩

theorem six_route_edge (hL : 7 ≤ L)
    (h : ¬(starTorusChart v k 0 ∈ A ↔ starTorusChart v k (starSpoke 0) ∈ A))
    (ha : starTorusChart v k (partner a) ∈ A ↔ starTorusChart v k 0 ∈ A)
    (hb : starTorusChart v k (reflectPoint (partner b)) ∈ A ↔
      starTorusChart v k (starSpoke 0) ∈ A) (i : Fin 6) :
    ∃ e ∈ wickBoundaryEdges TG A, SixMark v k a b i e := by
  obtain ⟨p, q, ⟨hp, hq, hd, hs, ht⟩, hn⟩ :=
    six_change (fun x ↦ starTorusChart v k x ∈ A) a b h ha hb i
  have he : (TG).Adj (starTorusChart v k p) (starTorusChart v k q) := by
    rw [← SimpleGraph.mem_neighborFinset, starTorus_image_neighbors (by omega : 3 ≤ L)]
    exact Finset.mem_image.mpr ⟨q, (mem_starPlanarNeighbors_iff _ _).mpr hd, rfl⟩
  refine ⟨Edge.ofAdj he, ?_, ?_⟩
  · rcases Edge.ofAdj_endpoints he with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [wickBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, hx, hy] <;> tauto
  · rcases Edge.ofAdj_endpoints he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨_, _, hp, hq, hx.symm, hy.symm, hs⟩
    · exact ⟨_, _, hq, hp, hx.symm, hy.symm, ht⟩

theorem left_partner (hL : 7 ≤ L) (hx : (TG).Adj v w)
    (hne : w ≠ starTorusChart v k (starSpoke 0)) :
    ∃ a, starTorusChart v k (partner a) = w := by
  have hm := ((TG).mem_neighborFinset v w).mpr hx
  have hs := starTorus_image_neighbors (by omega : 3 ≤ L) v k 0
  rw [starTorusChart_zero] at hs
  rw [hs, starPlanarNeighbors, Finset.image_image] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  simp only [Function.comp_apply, zero_add] at hj
  fin_cases j
  · exact (hne hj.symm).elim
  · exact ⟨0, hj⟩
  · exact ⟨1, hj⟩
  · exact ⟨2, hj⟩

theorem right_partner (hL : 7 ≤ L) (hx : (TG).Adj (starTorusChart v k (starSpoke 0)) w)
    (hne : w ≠ v) : ∃ b, starTorusChart v k (reflectPoint (partner b)) = w := by
  have hm := ((TG).mem_neighborFinset _ _).mpr hx
  rw [starTorus_image_neighbors (by omega : 3 ≤ L), starPlanarNeighbors,
    Finset.image_image] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  simp only [Function.comp_apply] at hj
  fin_cases j
  · exact ⟨1, hj⟩
  · exact ⟨0, hj⟩
  · change starTorusChart v k 0 = w at hj
    exact (hne (hj.symm.trans (starTorusChart_zero _ _))).elim
  · exact ⟨2, hj⟩

theorem six_edges (hL : 7 ≤ L) (h : (TG).Adj v w)
    {x y : TV} (hx : (TG).Adj v x) (hy : (TG).Adj w y)
    (hv : v ∈ A) (hw : w ∉ A) (hxa : x ∈ A) (hya : y ∉ A) :
    6 ≤ (wickBoundaryEdges TG A ∩ nearby 3 v).card := by
  have hm := ((TG).mem_neighborFinset _ _).mpr h
  rw [starTorus_neighborFinset (by omega : 3 ≤ L)] at hm
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
  have he : starTorusChart v k (starSpoke 0) = w := by
    rw [starTorusChart, starQuarterTurn_spoke, add_zero, hk]
  obtain ⟨a, ha⟩ := left_partner (k := k) hL hx (by rw [he]; exact ne_of_mem_of_not_mem hxa hw)
  obtain ⟨b, hb⟩ := right_partner (k := k) (v := v) hL (by rw [he]; exact hy)
    (ne_of_mem_of_not_mem hv hya).symm
  have hn : ¬(starTorusChart v k 0 ∈ A ↔ starTorusChart v k (starSpoke 0) ∈ A) := by
    simp [he, hv, hw]
  choose f hf ht using six_route_edge (a := a) (b := b) hL hn
    (by simp [ha, hv, hxa]) (by simp [hb, he, hw, hya])
  have hi : Function.Injective f := fun i j hij ↦ (ht i).unique hL (hij.symm ▸ ht j)
  have hs : Finset.univ.image f ⊆ wickBoundaryEdges TG A ∩ nearby 3 v := by
    intro e he'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he'
    exact Finset.mem_inter.mpr ⟨hf i, (ht i).near⟩
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    using Finset.card_le_card hs

end PEPSProofs.AmplitudeFinitePowers

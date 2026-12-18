import PEPSProofs.AmplitudeFinitePowersMarkedEvent
import PEPSProofs.AmplitudeFinitePowersSixCut

/-! Separate the exact singleton factor from insertions joined to another occupied vertex. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

variable {v : V} {A U : Finset V} {D : ℕ}

theorem isolated_boundary (hv : v ∉ A) (ha : ∀ x ∈ A, ¬G.Adj v x) :
    supportBoundaryCount G (insert v A) = G.degree v + supportBoundaryCount G A := by
  unfold supportBoundaryCount
  rw [Finset.sum_insert hv]
  have he : G.neighborFinset v \ insert v A = G.neighborFinset v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact and_iff_left_of_imp fun hx ↦ not_or.mpr ⟨hx.ne.symm, fun h ↦ ha x h hx⟩
  rw [he, SimpleGraph.card_neighborFinset_eq_degree]
  refine congrArg (G.degree v + ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
  refine congrArg Finset.card ?_
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  by_cases hy : y = v
  · subst y
    have hn : ¬G.Adj x v := fun h ↦ ha x hx h.symm
    simp [hn]
  · simp [hy]

def joined (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :=
  U.powerset.filter fun A ↦ v ∈ A ∧ ∃ x ∈ A, G.Adj v x

theorem insert_energy (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hv : v ∉ U) :
    energy G D (insert v U).powerset ≤
      (1 + (D : ℝ)⁻¹ ^ G.degree v) * energy G D U.powerset +
        energy G D (joined G (insert v U) v) := by
  unfold energy joined
  rw [Finset.sum_filter, Finset.sum_powerset_insert hv, Finset.sum_powerset_insert hv,
    add_mul, one_mul, Finset.mul_sum, add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_left ?_)))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A ha ↦ ?_
    have ho : v ∉ A := fun h ↦ hv (Finset.mem_powerset.mp ha h)
    by_cases hx : ∃ x ∈ A, G.Adj v x
    · obtain ⟨x, hx, he⟩ := hx
      rw [ite_eq_left ⟨Finset.mem_insert_self _ _, x, Finset.mem_insert_of_mem hx, he⟩]
      exact le_add_of_nonneg_left (by positivity)
    · push Not at hx
      rw [isolated_boundary ho hx, pow_add]
      exact le_add_of_nonneg_right (by split <;> positivity)
  · exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusEdgeEquiv torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def markConstant : ℝ := ((2 : ℝ) ^ 196) ^ 2

theorem joined_coarse (hD : (D : ℝ)⁻¹ ≤ 1 / 2) (hL : 7 ≤ L)
    {v w : TV} {S : Finset TV} (h : (TG).Adj v w) (hw : w ∉ S) :
    energy TG D (joined TG S v) ≤ markConstant * (D : ℝ)⁻¹ ^ 4 * energy TG D S.powerset := by
  let e := Edge.ofAdj h
  let R := nearby 2 e.val.1
  have hk (A : Finset TV) (ha : A ∈ joined TG S v) :
      4 ≤ (R ∩ wickBoundaryEdges TG A).card := by
    obtain ⟨hm, hv, _⟩ := Finset.mem_filter.mp ha
    have hn : w ∉ A := fun ht ↦ hw (Finset.mem_powerset.mp hm ht)
    rw [Finset.inter_comm]
    refine four_edges hL (e := e) ?_
    rcases Edge.ofAdj_endpoints h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [e, wickBoundaryEdges, hx, hy, hv, hn]
  refine (marked_event hD (Finset.filter_subset _ _) hk).trans ?_
  have hc : R.card ≤ 196 := by
    refine (nearby_card_le _ 2).trans ?_
    norm_num [integerOffsetBox, Int.card_Icc]
  have he := energy_nonneg TG D S.powerset
  unfold markConstant
  gcongr
  norm_num

theorem joined_fine (hD : (D : ℝ)⁻¹ ≤ 1 / 2) (hL : 7 ≤ L)
    {v w y : TV} {S : Finset TV} (h : (TG).Adj v w) (hw : w ∉ S) (hy : (TG).Adj w y) (ho : y ∉ S) :
    energy TG D (joined TG S v) ≤ markConstant * (D : ℝ)⁻¹ ^ 6 * energy TG D S.powerset := by
  have hk (A : Finset TV) (ha : A ∈ joined TG S v) :
      6 ≤ (nearby 3 v ∩ wickBoundaryEdges TG A).card := by
    obtain ⟨hm, hv, x, hx, he⟩ := Finset.mem_filter.mp ha
    have hs := Finset.mem_powerset.mp hm
    rw [Finset.inter_comm]
    exact six_edges hL h he hy hv (fun h ↦ hw (hs h)) hx (fun h ↦ ho (hs h))
  refine (marked_event hD (Finset.filter_subset _ _) hk).trans ?_
  have hc : (nearby 3 v).card ≤ 196 := by
    refine (nearby_card_le _ 3).trans ?_
    norm_num [integerOffsetBox, Int.card_Icc]
  have he := energy_nonneg TG D S.powerset
  unfold markConstant
  gcongr
  norm_num

end PEPSProofs.AmplitudeFinitePowers

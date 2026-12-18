import PEPSProofs.AmplitudeFinitePowersNeighborRatio
import PEPSProofs.AmplitudeFinitePowersCriticalSix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Grow the inactive connected component up to the readout and sum the costs of the deletions. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {v w o : TorusVertex L L} {r k : ℕ}
variable {O S B T : Finset (TorusVertex L L)}
variable {U : Finset (TorusVertex L L)} {D : ℕ}

theorem grow_connected (ht : ((TG).induce (T : Set TV)).Connected)
    (hw : w ∈ T) (ha : (TG).Adj v w) :
    ((TG).induce (↑(insert v T) : Set TV)).Connected := by
  rw [Finset.coe_insert, ← Set.singleton_union]
  exact SimpleGraph.connected_induce_union SimpleGraph.Preconnected.of_subsingleton
    ht.preconnected (Set.mem_singleton v) hw ha

def nearSteps (k : ℕ) (T U : Finset TV) (o : TV) :=
  windowSize k + 1 - T.card + (U ∩ squareWindow (2 * (5 * k)) o).card

omit [Fact (1 < L)] in
theorem nearSteps_erase (hv : v ∉ T) (hu : v ∈ U) (k : ℕ) (o : TV) :
    let n := nearSteps k (insert v T) (U.erase v) o
    n ≤ nearSteps k T U o ∧
      (n < nearSteps k T U o ∨ windowSize k < T.card ∧ v ∉ squareWindow (2 * (5 * k)) o) := by
  let W := squareWindow (2 * (5 * k)) o
  have he : (U.erase v) ∩ W = (U ∩ W).erase v := by ext; simp
  simp only [nearSteps, Finset.card_insert_of_notMem hv]
  have hW : squareWindow (2 * (5 * k)) o = W := rfl
  simp only [hW, he]
  by_cases hm : v ∈ W
  · have hc := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hu, hm⟩)
    omega
  have hc := Finset.card_erase_le (s := U ∩ W) (a := v)
  simp only [hm, not_false_eq_true, and_true]
  omega

theorem chain_step {n m u t : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : n ≤ m) (hu : u < t) (hc : n < m ∧ c ≤ 2 * a ∨ c ≤ b) :
    c + ((2 * n + 1) * a + u * b) ≤ (2 * m + 1) * a + t * b := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) ha
  have h₂ := mul_le_mul_of_nonneg_right (show (u : ℝ) + 1 ≤ t by exact_mod_cast hu) hb
  rcases hc with ⟨hl, hc⟩ | hc
  · have h₃ := mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ m by exact_mod_cast hl) ha
    linarith only [hc, h₂, h₃, hb]
  linarith only [hc, h₁, h₂]

theorem boxCost_nonneg (n : ℕ) : 0 ≤ boxCost n := by
  have hh : 0 ≤ halfCost := zero_le_one.trans one_le_halfCost
  unfold boxCost
  positivity

theorem chain_deviation [NeZero D] [Fact (2 < L)] {T U : Finset TV} (k : ℕ) (ho : o ∉ U)
    (ht : ((TG).induce (T : Set TV)).Connected) (hd : Disjoint T U) (hr : o ∉ T) :
    (∫ x, deviation U o x ∂gaussianGraphLaw TG D 1) ≤
      (2 * (nearSteps k T U o : ℝ) + 1) * Real.sqrt (D : ℝ)⁻¹ +
        U.card * (boxCost (windowSize k) * (D : ℝ)⁻¹ ^ k) := by
  have hb : 0 ≤ boxCost (windowSize k) * (D : ℝ)⁻¹ ^ k :=
    mul_nonneg (boxCost_nonneg _) (by positivity)
  obtain ⟨⟨a, ha⟩⟩ := ht.nonempty
  obtain ⟨p⟩ := TNLean.PEPS.torusGraph_connected.preconnected a o
  obtain ⟨e, _, hw, hv⟩ := p.exists_boundary_dart (T : Set TV) ha hr
  have hw' : e.fst ∉ U := Finset.disjoint_left.mp hd hw
  by_cases he : e.snd = o
  · have hadj := e.adj.symm
    rw [he] at hadj
    refine (adjacent_deviation (D := D) ho hw' hadj).trans ?_
    rw [add_mul, one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  have he' : o ∉ insert e.snd T := fun h ↦ (Finset.mem_insert.mp h).elim (Ne.symm he) hr
  have hg := grow_connected ht hw e.adj.symm
  have hs : Disjoint (insert e.snd T) (U.erase e.snd) :=
    Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _, hd.mono_right (Finset.erase_subset _ _)⟩
  have ih := chain_deviation k (Finset.notMem_mono (Finset.erase_subset _ _) ho) hg hs he'
  by_cases hu : e.snd ∈ U
  · refine (remove_change U o e.snd).trans ((add_le_add le_rfl ih).trans ?_)
    obtain ⟨hn, hc⟩ := nearSteps_erase hv hu k o
    refine chain_step (Real.sqrt_nonneg _) hb hn (Finset.card_erase_lt_of_mem hu) ?_
    rcases hc with h | ⟨hl, h⟩
    · have hw₀ : e.fst ∉ insert o U :=
        fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hr (h ▸ hw)) hw'
      exact .inl ⟨h, adjacent_change hu ho hw₀ e.adj.symm⟩
    exact .inr (distant_readout ht hl hd hw e.adj.symm h).2
  rw [Finset.erase_eq_of_notMem hu] at ih
  refine ih.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) (Real.sqrt_nonneg _)) le_rfl)
  rw [Nat.cast_le]
  unfold nearSteps
  exact Nat.add_le_add_right (Nat.sub_le_sub_left (Finset.card_le_card (Finset.subset_insert _ _)) _) _
termination_by Tᶜ.card
decreasing_by
  rw [Finset.compl_insert]
  exact Finset.card_erase_lt_of_mem (Finset.mem_compl.mpr hv)

theorem Domain.deviation_bound [NeZero D] (t : Domain L) (k : ℕ) :
    (∫ x, deviation t.active t.root x ∂law L D) ≤
      (4 * (windowSize k : ℝ) + 1) * Real.sqrt (D : ℝ)⁻¹ +
        t.size * (boxCost (windowSize k) * (D : ℝ)⁻¹ ^ k) := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨w, hw⟩ := t.punctured
  have ht : ((TG).induce (↑({w} : Finset TV) : Set TV)).Connected := by
    rw [Finset.coe_singleton]
    exact ⟨.of_subsingleton⟩
  have hd : Disjoint ({w} : Finset TV) t.active :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_mono (Finset.subset_insert _ _) hw)
  have hr : t.root ∉ ({w} : Finset TV) := fun h ↦ hw
    (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp h).symm))
  have hn : nearSteps k {w} t.active t.root ≤ 2 * windowSize k := by
    rw [nearSteps, Finset.card_singleton, Nat.add_sub_cancel, two_mul (windowSize k)]
    exact Nat.add_le_add_left ((Finset.card_le_card Finset.inter_subset_right).trans
      (window_card _ _)) _
  refine (chain_deviation (D := D) k t.root_inactive ht hd hr).trans
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.card_le)
        (mul_nonneg (boxCost_nonneg _) (by positivity))))
  exact_mod_cast (show 2 * nearSteps k {w} t.active t.root ≤ 4 * windowSize k by omega)

end PEPSProofs.AmplitudeFinitePowers

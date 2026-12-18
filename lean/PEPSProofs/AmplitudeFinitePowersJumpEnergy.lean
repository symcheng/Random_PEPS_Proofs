import PEPSProofs.AmplitudeFinitePowersJumps

/-! The fourth-power cost also holds for general finite colors pinned to a common exterior value. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusEdgeEquiv torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {S : Finset (TorusVertex L L)} {σ : TorusVertex L L → C}

omit [Fact (2 < L)] in
theorem jumps_touching {c : C} (hp : σ ∈ pinned S c) : jumps TG σ ⊆ touching S := by
  intro e he
  have hn := (Finset.mem_filter.mp he).2
  by_cases h : e.val.1 ∈ S
  · exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_image.mpr
      ⟨⟨e, Or.inl rfl⟩, Finset.mem_univ _, rfl⟩⟩
  have h' : e.val.2 ∈ S := by
    by_contra he'
    exact hn ((mem_pinned.mp hp _ h).trans (mem_pinned.mp hp _ he').symm)
  exact Finset.mem_biUnion.mpr ⟨_, h', Finset.mem_image.mpr
    ⟨⟨e, Or.inr rfl⟩, Finset.mem_univ _, rfl⟩⟩

theorem jump_energy (hL : 7 ≤ L) {w : TV} (hw : w ∉ S) (c : C) {q : ℝ} (hq : 0 ≤ q)
    (hu : (Fintype.card C * Fintype.card C : ℝ) * q ≤ 1) :
    (∑ σ ∈ pinned S c, q ^ (jumps TG σ).card) ≤
      Real.exp (4 * S.card * ((2 : ℝ) ^ 676 * ((Fintype.card C * Fintype.card C : ℝ) * q) ^ 4)) := by
  let near := fun e : Edge TG ↦ nearby 2 e.val.1
  let far := fun e : Edge TG ↦ nearby 6 e.val.1
  refine (jump_sum TNLean.PEPS.torusGraph_connected.preconnected hw c hq).trans ?_
  refine (packing_sum (small := near) (large := far) (k := 4) (m := 676)
    _ (touching S) ?_ nearby_center (fun _ _ ↦ nearby_double) (fun e ↦ nearby_card e.val.1)
    ?_ (by positivity) hu).trans ?_
  · intro F hf
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hf
    exact jumps_touching hσ
  · intro F hf e he
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨A, ha, hs⟩ := jump_cut he
    exact (four_edges hL ha).trans (Finset.card_le_card (Finset.inter_subset_inter hs le_rfl))
  · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast touching_card S

theorem jump_distance {k : ℕ} (s t : Equiv.Perm (Fin k)) (hne : s ≠ t) :
    1 ≤ wickSpinDistance s t := by
  have hi : s⁻¹ * t ≠ 1 := by simpa [inv_mul_eq_one] using hne
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (mt Equiv.Perm.support_eq_empty_iff.mp hi))
  have hm := twice_wickCycleCount_le_support (s⁻¹ * t)
  unfold wickSpinDistance wickSpinLength
  omega

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D k : ℕ}

theorem spin_jumps (hD : 0 < D) (π : V → Equiv.Perm (Fin k)) :
    wickGraphSpinWeight G D π ≤ (D : ℝ)⁻¹ ^ (jumps G π).card := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  unfold wickGraphSpinWeight
  rw [← Finset.prod_const, jumps, Finset.prod_filter]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ wickSpinEdgeWeight_nonneg (by positivity) _ _)
    (fun e _ ↦ ?_)
  split
  · rename_i h
    simpa only [pow_one, wickSpinEdgeWeight] using pow_le_pow_of_le_one (by positivity : 0 ≤ (D : ℝ)⁻¹)
      (inv_le_one_of_one_le₀ hd) (jump_distance _ _ h)
  · exact wickSpinEdgeWeight_le_one hd _ _

def spinCost (k : ℕ) : ℝ :=
  4 * 2 ^ 676 * ((k.factorial : ℝ) * k.factorial) ^ 4

theorem pinned_energy (hL : 7 ≤ L) {w : TV} (hw : w ∉ S)
    (hD : 0 < D) (hk : k.factorial * k.factorial ≤ D) :
    (∑ π ∈ pinned S (1 : Equiv.Perm (Fin k)), wickGraphSpinWeight TG D π) ≤
      Real.exp (spinCost k * S.card * (D : ℝ)⁻¹ ^ 4) := by
  have hu : (Fintype.card (Equiv.Perm (Fin k)) * Fintype.card (Equiv.Perm (Fin k)) : ℝ) *
      (D : ℝ)⁻¹ ≤ 1 := by
    rw [Fintype.card_perm, Fintype.card_fin, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast hk
  refine (Finset.sum_le_sum fun π _ ↦ spin_jumps (G := TG) hD π).trans ?_
  refine (jump_energy hL hw _ (by positivity) hu).trans_eq ?_
  rw [Fintype.card_perm, Fintype.card_fin, spinCost]
  congr 1
  generalize (2 : ℝ) ^ 676 = K
  ring

end PEPSProofs.AmplitudeFinitePowers

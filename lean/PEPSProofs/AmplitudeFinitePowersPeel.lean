import PEPSProofs.AmplitudeFinitePowersIsolated

/-! Peel from a pin. The first step may pay D⁻⁴. All remaining steps pay only D⁻⁶ beyond the singleton factor. -/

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
variable {D : ℕ} {S : Finset (TorusVertex L L)} {v w : TorusVertex L L}

def singletonFactor (D : ℕ) := 1 + (D : ℝ)⁻¹ ^ 4

def charge (D k : ℕ) := 2 * markConstant * (D : ℝ)⁻¹ ^ k

theorem charge_nonneg (D k : ℕ) : 0 ≤ charge D k := by
  unfold charge markConstant
  positivity

theorem absorb_weight {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : t ≤ 1 / 2)
    (h : a ≤ b + t * a) : a ≤ Real.exp (2 * t) * b := by
  have hm : a ≤ 2 * b := by linarith only [h, mul_le_mul_of_nonneg_right hu ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hb)
  linarith only [h, mul_le_mul_of_nonneg_left hm ht]

theorem peel_step {k : ℕ} (hv : v ∈ S)
    (hu : markConstant * (D : ℝ)⁻¹ ^ k ≤ 1 / 2)
    (hj : energy TG D (joined TG S v) ≤
      markConstant * (D : ℝ)⁻¹ ^ k * energy TG D S.powerset) :
    energy TG D S.powerset ≤
      Real.exp (charge D k) * (singletonFactor D * energy TG D (S.erase v).powerset) := by
  have hb : 0 ≤ singletonFactor D := by unfold singletonFactor; positivity
  have hi := insert_energy TG D (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, torus_degree_four] at hi
  rw [charge, mul_assoc 2]
  exact absorb_weight (energy_nonneg _ _ _) (mul_nonneg hb (energy_nonneg _ _ _))
    (by unfold markConstant; positivity) hu (hi.trans (add_le_add le_rfl hj))

def ExteriorPair (S : Finset TV) := ∃ w ∉ S, ∃ y ∉ S, (TG).Adj w y

theorem ExteriorPair.front (hp : ExteriorPair S) (hs : S.Nonempty) :
    ∃ v ∈ S, ∃ w ∉ S, (TG).Adj v w ∧ ∃ y ∉ S, (TG).Adj w y := by
  obtain ⟨w, hw, y, hy, ha⟩ := hp
  obtain ⟨x, hx⟩ := hs
  let B : Set TV := {u | u ∉ S ∧ ∃ z ∉ S, (TG).Adj u z}
  have hb : w ∈ B := ⟨hw, y, hy, ha⟩
  have ho : x ∉ B := fun h ↦ h.1 hx
  obtain ⟨p⟩ := TNLean.PEPS.torusGraph_connected.preconnected w x
  obtain ⟨e, _, h₀, h₁⟩ := p.exists_boundary_dart B hb ho
  have he : e.snd ∈ S := by
    by_contra hn
    exact h₁ ⟨hn, e.fst, h₀.1, e.adj.symm⟩
  exact ⟨e.snd, he, e.fst, h₀.1, e.adj.symm, h₀.2⟩

theorem ExteriorPair.energy_bound (hL : 7 ≤ L) (hq : (D : ℝ)⁻¹ ≤ 1 / 2)
    (hu : markConstant * (D : ℝ)⁻¹ ^ 6 ≤ 1 / 2) (hp : ExteriorPair S) :
    energy TG D S.powerset ≤ (Real.exp (charge D 6) * singletonFactor D) ^ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [energy, supportBoundaryCount]
    obtain ⟨v, hv, w, hw, ha, y, hy, hb⟩ := hp.front hs
    have hn : ExteriorPair (S.erase v) := ⟨v, Finset.notMem_erase _ _, w,
      fun h ↦ hw (Finset.mem_erase.mp h).2, ha⟩
    refine (peel_step hv hu (joined_fine hq hL ha hw hb hy)).trans ?_
    rw [← Finset.card_erase_add_one hv, pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ (Finset.erase_ssubset hv) hn)
      (by unfold singletonFactor; positivity)

theorem peeled_energy (hL : 7 ≤ L) (hq : (D : ℝ)⁻¹ ≤ 1 / 2)
    (h4 : markConstant * (D : ℝ)⁻¹ ^ 4 ≤ 1 / 2)
    (h6 : markConstant * (D : ℝ)⁻¹ ^ 6 ≤ 1 / 2) (hw : w ∉ S) :
    energy TG D S.powerset ≤ Real.exp (charge D 4 + S.card * charge D 6) *
      singletonFactor D ^ S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa [energy, supportBoundaryCount] using Real.one_le_exp_iff.mpr (charge_nonneg D 4)
  obtain ⟨x, hx⟩ := hs
  obtain ⟨p⟩ := TNLean.PEPS.torusGraph_connected.preconnected x w
  obtain ⟨e, _, hv, ho⟩ := p.exists_boundary_dart (S : Set _) hx hw
  have hp : ExteriorPair (S.erase e.fst) :=
    ⟨e.fst, Finset.notMem_erase _ _, e.snd, fun h ↦ ho (Finset.mem_erase.mp h).2, e.adj⟩
  have hu := hp.energy_bound hL hq h6
  refine (peel_step hv h4 (joined_coarse hq hL e.adj ho)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by unfold singletonFactor; positivity)) (Real.exp_pos _).le) ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have hl : ((S.erase e.fst).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (charge_nonneg D 6))
  rw [Real.exp_add, ← Finset.card_erase_add_one hv, pow_succ' (singletonFactor D)]
  rw [Finset.card_erase_add_one hv]
  have ht : 0 ≤ singletonFactor D := by unfold singletonFactor; positivity
  rw [mul_left_comm (singletonFactor D), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (by positivity)

end PEPSProofs.AmplitudeFinitePowers

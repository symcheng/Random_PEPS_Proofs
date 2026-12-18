import PEPSProofs.AmplitudeFinitePowersMeshPeel
import PEPSProofs.AmplitudeFinitePowersBlockLower

/-! Volume-independent estimates for n ≤ 4D⁶. Keep the actual distance cost on tori of side at least seven. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S A : Finset (TorusVertex L L)} {v : TorusVertex L L}
variable {T : Finset (Finset (TorusVertex L L))} {k : ℕ}

def secondCap := Real.exp (1 + 8 * markConstant)

theorem second_cap (hL : 7 ≤ L) (hd : SmallBonds D) (hv : v ∉ S) (hs : S.card ≤ 4 * D ^ 6) :
    second S D ≤ secondCap := by
  have h := peeled_energy hL hd.1 hd.2.1 hd.2.2 hv
  rw [unit_energy, mul_comm] at h
  refine (le_of_mul_le_mul_right h (pow_pos (singletonFactor_pos _) _)).trans ?_
  have hu : charge D 4 ≤ 1 := by
    rw [charge, mul_assoc]
    linarith only [hd.2.1]
  refine Real.exp_le_exp.mpr (add_le_add hu ?_)
  have hs' : (S.card : ℝ) ≤ 4 * (D : ℝ) ^ 6 := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hs' (charge_nonneg _ _)).trans_eq ?_
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  unfold charge
  field_simp
  ring

def switchRate (D : ℕ) := 6 * stepCost 1 * (D : ℝ)⁻¹

theorem distance_rate {m : ℕ} (hm : m ≤ 4 * D ^ 6 + 1) :
    2 * (Nat.sqrt m : ℝ) * stepCost (D : ℝ)⁻¹ ≤ switchRate D := by
  have hj : Nat.sqrt m ≤ 3 * D ^ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    refine (Nat.sqrt_le' m).trans (hm.trans ?_)
    have hp : 1 ≤ D ^ 6 := Nat.one_le_pow _ _ (NeZero.pos D)
    nlinarith
  have hj' : (Nat.sqrt m : ℝ) ≤ 3 * (D : ℝ) ^ 3 := by exact_mod_cast hj
  have ht : stepCost (D : ℝ)⁻¹ = stepCost 1 * (D : ℝ)⁻¹ ^ 4 := by simp [stepCost]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' zero_le_two)
    (by unfold stepCost; positivity)).trans_eq ?_
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  rw [ht, switchRate]
  field_simp
  ring

theorem Domain.rate_magnet (t : Domain L) (hL : 7 ≤ L) (hq : (D : ℝ)⁻¹ ≤ 1 / 2)
    (hn : t.size ≤ 4 * D ^ 6) :
    Real.exp (-switchRate D) * energy TG D t.active.powerset ≤
      magnet TG (D : ℝ)⁻¹ (insert t.root t.active) t.root := by
  obtain ⟨w, hw⟩ := t.punctured
  have hc : (insert t.root t.active).card ≤ 4 * D ^ 6 + 1 := by
    rw [Finset.card_insert_of_notMem t.root_inactive]
    exact Nat.add_le_add_right (t.card_le.trans hn) _
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have hs : energy TG D t.active.powerset ≤ energy TG D (insert t.root t.active).powerset := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr (Finset.subset_insert _ _)) (fun _ _ _ ↦ by positivity)
  have hm := magnet_nonneg (G := TG) (insert t.root t.active) t.root (by positivity) hq
  have hp (x : TV) (hx : x ∉ insert t.root t.active) := (exterior_energy (D := D) hx).le
  refine hs.trans ((escape_bound hw t.root (by unfold stepCost; positivity) _ hm hp
    (torus_step hL (by positivity) hq _)).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (distance_rate hc)) hm

theorem Domain.switched_rate (t : Domain L) (hL : 7 ≤ L) (hd : SmallBonds D)
    (hn : t.size ≤ 4 * D ^ 6) :
    (∫ x, unitZ t.active x ^ 2 * t.P D x ∂law L D) ≤ switchRate D * secondCap := by
  have hm := t.rate_magnet hL hd.1 hn
  rw [magnet_energy t.root_inactive, unit_energy, ← (eq_div_iff
    (pow_ne_zero _ (singletonFactor_pos D).ne')).mp (rescaled_square (D := D) t.root_inactive),
    unit_switch t.root_inactive] at hm
  have he : (∫ x, unitZ t.active x ^ 2 * t.P D x ∂law L D) =
      ∫ x, unitZ t.active x ^ 2 * cavityP t.active t.root x ∂law L D := by
    apply integral_congr_ae
    filter_upwards [t.cavity (D := D)] with x hx
    rw [hx]
  rw [he]
  refine le_trans (b := (1 - Real.exp (-switchRate D)) * second t.active D) ?_ ?_
  · apply le_of_mul_le_mul_right _ (pow_pos (singletonFactor_pos D) t.active.card)
    unfold second law
    linarith only [hm]
  exact mul_le_mul (by linarith only [Real.add_one_le_exp (-switchRate D)])
    (second_cap hL hd t.root_inactive (t.card_le.trans hn))
    (zero_le_one.trans (unit_square_lower _)) (by unfold switchRate stepCost; positivity)

theorem mesh_diff_uniform (hL : 7 ≤ L) (hd : SmallBonds D) (hv : v ∉ S)
    (hs : S.card ≤ 4 * D ^ 6) (hk : 0 < k) (hkd : k ≤ 6 * D ^ 3)
    (hf : FitsSquare v (6 * D ^ 3) S) :
    second S D - second (retained v k S) D ≤
      (markConstant * (D : ℝ)⁻¹ ^ 4 + 144 * markConstant / (k : ℝ)) * secondCap := by
  have hmc : 0 ≤ markConstant := by unfold markConstant; positivity
  have hm : ((S \ retained v k S).card : ℝ) * (k : ℝ) ≤ 4 * (6 * (D : ℝ) ^ 3) ^ 2 := by
    exact_mod_cast mesh_cost hkd hf
  refine (mesh_loss hL hd.1 hv k).trans (mul_le_mul (add_le_add le_rfl ?_)
    (second_cap hL hd hv hs) (integral_nonneg (fun _ ↦ sq_nonneg _)) (by positivity))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < k), mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  field_simp
  ring

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem tile_penalty (v : TV) (k : ℕ) (hs : S.card ≤ 4 * D ^ 6) :
    (tiles v k S).card * penaltyCost (k ^ 2) * (D : ℝ)⁻¹ ^ 8 ≤
      4 * penaltyCost (k ^ 2) * (D : ℝ)⁻¹ ^ 2 := by
  have hu : (tiles v k S).card ≤ S.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have ht : ((tiles v k S).card : ℝ) ≤ 4 * (D : ℝ) ^ 6 := by exact_mod_cast hu.trans hs
  have hp : 0 ≤ penaltyCost (k ^ 2) := by unfold penaltyCost; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hp)
    (by positivity)).trans_eq ?_
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  field_simp

def gridBound (r : ℝ) (k D : ℕ) :=
  4 * penaltyCost (k ^ 2) * (D : ℝ)⁻¹ ^ 2 + (3 * secondCap + 1) / r +
    gain r * (switchRate D * secondCap +
      (markConstant * (D : ℝ)⁻¹ ^ 4 + 144 * markConstant / (k : ℝ)) * secondCap) +
    (2 : ℝ) ^ 38 * (D : ℝ)⁻¹ ^ 2

omit [Fact (2 < L)] in
theorem Domain.grid6 (t : Domain L) (hd : SmallBonds D) (hn : t.size ≤ 4 * D ^ 6)
    (hk : 0 < k) (hkd : k ≤ 6 * D ^ 3) {r : ℝ} (hr : 0 < r) :
    (∫ x, t.P D x ∂law L D) ≤ gridBound r k D := by
  unfold gridBound
  by_cases hL : 7 ≤ L
  · have : Fact (2 < L) := ⟨t.side⟩
    obtain ⟨o, ho, hf⟩ := t.enclosing_square (NeZero.pos D) hn
    have hs := t.card_le.trans hn
    have hb : (tiles o k t.active).biUnion id ⊆ t.active := by
      rw [tiles_union]
      exact Finset.filter_subset _ _
    have hp := t.block_transfer (D := D) (tiles_separated o k t.active)
      (fun _ ha ↦ tiles_size hk ha) hb hr
    dsimp only at hp
    rw [tiles_union] at hp
    refine le_add_of_le_of_nonneg (hp.trans ?_) (by positivity)
    exact add_le_add (add_le_add (tile_penalty o k hs)
      (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (second_cap hL hd ho hs) (by norm_num)) le_rfl) hr.le))
      (mul_le_mul_of_nonneg_left (add_le_add (t.switched_rate hL hd hn)
        (mesh_diff_uniform hL hd ho hs hk hkd hf)) (by unfold gain; positivity))
  · refine le_add_of_nonneg_of_le ?_ ?_
    · unfold gain penaltyCost switchRate secondCap markConstant stepCost
      positivity
    have hs := t.active_le.trans (Nat.pow_le_pow_left (by omega : L ≤ 6) 2)
    refine t.purity_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end PEPSProofs.AmplitudeFinitePowers

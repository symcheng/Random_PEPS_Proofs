import PEPSProofs.AmplitudeFinitePowersBallExterior

/-! Control the residual four-replica sum, allowing all sites of the torus to be free. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {σ τ : V → WickSpin} {D : ℕ}

theorem jump_fiber_free (hc : G.Preconnected) (w : V) (T : Finset (V → WickSpin))
    (F : Finset (Edge G)) :
    (T.filter fun σ ↦ jumps G σ = F).card ≤ 24 * (576 ^ F.card) := by
  classical
  let f := fun σ : V → WickSpin ↦ (σ w, jumpLabels F σ)
  let U := T.filter fun σ ↦ jumps G σ = F
  have hm {σ : V → WickSpin} (h : σ ∈ U) :
      σ ∈ (pinned (Finset.univ.erase w) (σ w)).filter (fun ρ ↦ jumps G ρ = F) := by
    refine Finset.mem_filter.mpr ⟨mem_pinned.mpr (fun x hx ↦ ?_), (Finset.mem_filter.mp h).2⟩
    have he : x = w := by simpa using hx
    rw [he]
  have hi : Set.InjOn f (↑U : Set (V → WickSpin)) := by
    intro σ hσ τ hτ he
    have hp := hm hσ
    have hq := hm hτ
    rw [show τ w = σ w from (congrArg Prod.fst he).symm] at hq
    exact jump_inj hc (Finset.notMem_erase _ _) F hp hq (congrArg Prod.snd he)
  rw [← Finset.card_image_of_injOn hi]
  refine (Finset.card_le_univ _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_perm,
    Fintype.card_fin]
  norm_num [Nat.factorial]

theorem jump_sum_free (hc : G.Preconnected) (w : V) (T : Finset (V → WickSpin))
    {q : ℝ} (hq : 0 ≤ q) :
    (∑ σ ∈ T, q ^ (jumps G σ).card) ≤ 24 * ∑ F ∈ T.image (jumps G), (576 * q) ^ F.card := by
  have hm : ∀ σ ∈ T, jumps G σ ∈ T.image (jumps G) := fun _ h ↦ Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun F _ ↦ ?_
  rw [mul_pow, ← mul_assoc]
  calc
    _ = ∑ _ ∈ T.filter (fun σ ↦ jumps G σ = F), q ^ F.card :=
      Finset.sum_congr rfl fun σ hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast jump_fiber_free hc w T F) (by positivity)

open TNLean.PEPS (TorusVertex torusGraph)
variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {A : Finset (TorusVertex L L)} {u : TorusVertex L L}

def sixthCost : ℝ := 4 * 2 ^ 1444 * 576 ^ 6

theorem reduced_energy (hL : 7 ≤ L) (hD : 576 ≤ D) (hp : PairedExterior TG A) :
    (∑ τ ∈ reduced TG A, wickGraphSpinWeight TG D τ) ≤
      24 * Real.exp (sixthCost * A.card * (D : ℝ)⁻¹ ^ 6) := by
  have hd : 0 < D := by omega
  have hu : 576 * (D : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast hD
  refine (Finset.sum_le_sum fun τ _ ↦ spin_jumps (G := TG) hd τ).trans ?_
  refine (jump_sum_free TNLean.PEPS.torusGraph_connected.preconnected (0, 0) _ (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left ((packed_jumps hp (Finset.Subset.refl _) hL
    (by positivity) hu).trans_eq ?_) (by norm_num)
  unfold sixthCost
  congr 1
  generalize (2 : ℝ) ^ 1444 = K
  ring

omit [Fact (2 < L)] in
theorem reduced_small (A : Finset TV) (hL : L ≤ 6) (hd : 0 < D) :
    (∑ τ ∈ reduced TG A, wickGraphSpinWeight TG D τ) ≤ Real.exp 864 := by
  have hc : (reduced TG A).card ≤ 24 ^ 36 := by
    have hl : Fintype.card TV ≤ 36 := by
      rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin]
      exact Nat.mul_le_mul hL hL
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hl
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  calc
    _ ≤ ∑ _ ∈ reduced TG A, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦
      (spin_jumps (G := TG) hd σ).trans (pow_le_one₀ (by positivity) hq)
    _ = ((reduced TG A).card : ℝ) := by simp
    _ ≤ (24 : ℝ) ^ 36 := by exact_mod_cast hc
    _ ≤ Real.exp 24 ^ 36 := pow_le_pow_left₀ (by norm_num) (by
      linarith only [Real.add_one_le_exp 24]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem siteFourth_range (hd : 0 < D) :
    1 ≤ siteFourth ((D : ℝ)⁻¹ ^ 4) ∧ siteFourth ((D : ℝ)⁻¹ ^ 4) ≤ 24 := by
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hu := pow_le_one₀ (by positivity : 0 ≤ (D : ℝ)⁻¹) hq (n := 4)
  constructor
  · unfold siteFourth
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  · refine le_trans (b := siteFourth 1) ?_ (by norm_num [siteFourth])
    unfold siteFourth
    gcongr

theorem unit_fourth_hull [NeZero D] {B : Finset TV} (hab : A ⊆ B)
    (hcard : B.card ≤ A.card + 2) :
    (∫ x, unitZ A x ^ 4 ∂Domain.law L D) ≤
      24 ^ 2 * ∑ τ ∈ reduced TG B, wickGraphSpinWeight TG D τ := by
  have hs : pinned A (1 : WickSpin) ⊆ pinned B 1 := fun _ h ↦ mem_pinned.mpr
    fun v hv ↦ mem_pinned.mp h v (fun ha ↦ hv (hab ha))
  have hw : (∑ σ ∈ pinned A (1 : WickSpin), wickGraphSpinWeight TG D σ) ≤
      ∑ σ ∈ pinned B (1 : WickSpin), wickGraphSpinWeight TG D σ :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ wickGraphSpinWeight_nonneg (by positivity) _)
  obtain ⟨hl, hu⟩ := siteFourth_range (NeZero.pos D)
  have hp := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_left _ (pow_pos hp A.card)
  rw [← unit_fourth, ← mul_assoc]
  refine (partition_spin A 4).trans (hw.trans ((sum_clear B D
    (fun _ ↦ TNLean.PEPS.card_torusIncidentEdge _)).trans ?_))
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg
    (fun _ _ ↦ wickGraphSpinWeight_nonneg (by positivity) _))
  refine (pow_le_pow_right₀ hl hcard).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu _) (by positivity)

def directionCost (n D : ℕ) := 912 + sixthCost * ((n : ℝ) + 2) * (D : ℝ)⁻¹ ^ 6

omit [Fact (2 < L)] in
theorem Domain.direction_fourth [NeZero D] (t : Domain L) (hd : 576 ≤ D) :
    (∫ x, unitZ t.active x ^ 4 ∂Domain.law L D) ≤ Real.exp (directionCost t.size D) := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨B, hb, hc, hp⟩ := t.paired_hull
  have hn : (B.card : ℝ) ≤ (t.size : ℝ) + 2 := by
    exact_mod_cast hc.trans (Nat.add_le_add_right t.card_le 2)
  have hq : (24 : ℝ) ≤ Real.exp 24 := by linarith only [Real.add_one_le_exp 24]
  have hh : 0 < sixthCost := by unfold sixthCost; positivity
  refine (unit_fourth_hull hb hc).trans ?_
  have he : (∑ τ ∈ reduced TG B, wickGraphSpinWeight TG D τ) ≤
      Real.exp (864 + sixthCost * ((t.size : ℝ) + 2) * (D : ℝ)⁻¹ ^ 6) := by
    by_cases hL : 7 ≤ L
    · refine (reduced_energy hL hd hp).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul (hq.trans (Real.exp_le_exp.mpr (by norm_num)))
        (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact (reduced_small B (by omega) (NeZero.pos D)).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 24 ^ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq 2) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← add_assoc, directionCost]
  norm_num

end PEPSProofs.AmplitudeFinitePowers

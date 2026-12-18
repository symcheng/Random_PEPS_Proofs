import PEPSProofs.CheckerboardArmPrefix

/-! Actual black-arm costs on the continuation tree, with one scalar exit per deletion. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {start : Cut G} {arms : Finset V}
  (hsel : arms ⊆ start.selected.image Prod.fst)
  (hind : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
  (pick : ∀ r : Finset V, r.Nonempty → ↥r)
  {n : ℕ}

variable (black : V → Bool) (cost : ℕ → Cut G → ℝ) (hn : ∀ n a, 0 ≤ cost n a)

def cbArmCostTree : BlackArmTree (ArmContinuation start arms) :=
  ArmContinuation.tree start arms hsel hind pick (cbArmBase start) (cbArm_base_nonneg start)
    (fun n s ↦ cbArmExit s.cut black (pick (arms \ s.done) s.remaining_nonempty).val (cost n))
    (fun n _ ↦ cbArm_exit_nonneg _ _ _ (hn n))
    (fun s ↦ cost 0 s.cut) (fun s ↦ hn 0 s.cut)

local notation "T" => cbArmCostTree hsel hind pick black cost hn

def cbArmCostBonus (n : ℕ) (s : ArmContinuation start arms (n + 1)) (J : (T).Choice n s) :=
  cbArmBonus hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg n s J

local notation "W" => cbArmCostBonus hsel hind pick black cost hn

theorem cbArm_cost_bonus_nonneg (n : ℕ) (s : ArmContinuation start arms (n + 1)) (J : (T).Choice n s) :
    0 ≤ (W) n s J := by
  exact cbArm_bonus_nonneg hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg n s J

local notation "N" => cbArm_cost_bonus_nonneg hsel hind pick black cost hn

theorem cbArm_tree_pullback (s : ArmContinuation start arms (n + 1)) :
    let b := pick (arms \ s.done) s.remaining_nonempty
    (cbArmAdjusted T W N).pullback n s (fun y ↦ cost n y.cut) =
      (cbArmBase s.cut b.val + cbArmSurcharge s.cut b.val) * cbArmInput s.cut b.val true (cost n) := by
  exact cbArm_adjusted_input hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg s (cost n)

theorem cbArm_tree_step (hblack : ∀ b ∈ arms, black b = true)
    (hstep : ∀ n (c : Cut G) (b : V), b ∈ c.selectedEndpoints →
      cost (n + 1) c ≤ cbGenerationUpdate c black b (cost n))
    (n : ℕ) (s : ArmContinuation start arms (n + 1)) :
    cost (n + 1) s.cut ≤ (Real.sqrt ((cbArmAdjusted T W N).pullback n s (fun y ↦ cost n y.cut)) +
      Real.sqrt ((T).scalar n s)) ^ 2 := by
  let b := pick (arms \ s.done) s.remaining_nonempty
  have hb := hblack b.val (Finset.mem_sdiff.mp b.property).1
  refine (hstep n s.cut b.val (cbArm_remaining hsel s b.property)).trans ?_
  rw [cbArm_tree_pullback, cbArm_update _ _ _ hb (hn n)]
  exact le_rfl

theorem cbArm_cost_bonus_zero (n : ℕ) (s : ArmContinuation start arms (n + 2))
    (J : (T).Choice (n + 1) s) : (W) (n + 1) s J = 0 := by
  exact cbArm_bonus_zero hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg n s J

def cbArmMatrixTotal (n : ℕ) (s : ArmContinuation start arms n) :=
  (cbArmAdjusted T W N).matrixMass n s

theorem cbArm_matrix_total (k : ℕ) (s : ArmContinuation start arms (1 + k)) :
    cbArmMatrixTotal hsel hind pick black cost hn (1 + k) s =
      (T).matrixMass (1 + k) s + (T).prefixMass 1 k s (cbArmLastCost T W) := by
  exact cbArm_adjusted_matrix T W N (cbArm_cost_bonus_zero hsel hind pick black cost hn) k s

def cbArmTreePrice (n : ℕ) (s : ArmContinuation start arms n) :=
  (Real.sqrt (cbArmMatrixTotal hsel hind pick black cost hn n s) +
    ∑ l, Real.sqrt ((T).scalarMass n s l)) ^ 2

theorem cbArm_tree_bound (hblack : ∀ b ∈ arms, black b = true)
    (hstep : ∀ n (c : Cut G) (b : V), b ∈ c.selectedEndpoints →
      cost (n + 1) c ≤ cbGenerationUpdate c black b (cost n))
    (n : ℕ) (s : ArmContinuation start arms n) :
    cost n s.cut ≤ cbArmTreePrice hsel hind pick black cost hn n s := by
  cases n with
  | zero =>
    simp only [cbArmTreePrice, cbArmMatrixTotal, BlackArmTree.matrixMass, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change cost 0 s.cut ≤ Real.sqrt (cost 0 s.cut) ^ 2
    exact (Real.sq_sqrt (hn 0 s.cut)).symm.le
  | succ k =>
    revert s
    rw [Nat.add_comm k 1]
    intro s
    unfold cbArmTreePrice
    rw [cbArm_matrix_total]
    exact cbArm_corrected_minkowski T W N (cbArm_cost_bonus_zero hsel hind pick black cost hn)
      (fun m y ↦ cost m y.cut) (fun _ ↦ le_rfl)
      (cbArm_tree_step hsel hind pick black cost hn hblack hstep) k s

theorem cbArm_old_matrix (hold : ∃ a ∈ start.selectedEndpoints, a ∉ arms)
    (n : ℕ) (s : ArmContinuation start arms n) :
    cbArmMatrixTotal hsel hind pick black cost hn n s = (T).matrixMass n s := by
  cases n with
  | zero => rfl
  | succ k =>
    revert s
    rw [Nat.add_comm k 1]
    intro s
    rw [cbArm_matrix_total]
    refine add_eq_left.mpr ?_
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    exact mul_eq_zero_of_right _ (cbArm_last_old hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg _ hold)

theorem cbArm_isolated_matrix (k : ℕ) (initial : ArmContinuation start arms (1 + k))
    (hi : initial.done = ∅) (hstart : start.selected.image Prod.fst = arms) :
    let done := ArmContinuation.scheduledDone arms pick k initial.done \ initial.done
    ∃ s : ArmContinuation start arms 1, s.done = done ∧ (∀ a ∈ s.done, s.inputs a = ∅) ∧
      cbArmMatrixTotal hsel hind pick black cost hn (1 + k) initial = (T).matrixMass (1 + k) initial +
        (∏ a : ↥done, cbArmBase start a.val / (6 : ℝ) ^ (start.freshNeighbors a.val).card) *
          (cbArmExtra start (pick (arms \ s.done) s.remaining_nonempty).val *
            cbArmInput s.cut (pick (arms \ s.done) s.remaining_nonempty).val true (cost 0)) := by
  intro done
  obtain ⟨s, hd, he, hc⟩ := cbArm_singleton_correction
    hsel hind pick (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg k initial hi hstart (cost 0) (fun _ ↦ rfl)
  refine ⟨s, hd, he, ?_⟩
  rw [cbArm_matrix_total]
  exact congrArg (_ + ·) hc

end PEPSProofs.ReadoutBorn

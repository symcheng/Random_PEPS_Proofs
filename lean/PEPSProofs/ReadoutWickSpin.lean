import PEPSProofs.ReadoutWick
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Real.Sqrt

/-! The four-copy spin states and their one- and two-predecessor charges. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

abbrev WickSpin := Equiv.Perm (Fin 4)

/-- At least one label in each replica pair is moved. The fixed labels are precisely
the absent copies after expanding the centered tensors. -/
def wickSpinAllowed (σ : WickSpin) : Bool :=
  !(σ 0 == 0 && σ 1 == 1) && !(σ 2 == 2 && σ 3 == 3)

def wickSpinStates : Finset WickSpin := Finset.univ.filter fun σ ↦ wickSpinAllowed σ

theorem wickSpinStates_card : wickSpinStates.card = 21 := by decide +kernel

/-- Cayley length in transpositions. The fixed points contribute zero to the length. -/
def wickSpinLength {J : Type*} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) : ℕ :=
  σ.support.card - σ.cycleType.card

def wickSpinDistance {J : Type*} [Fintype J] [DecidableEq J] (σ τ : Equiv.Perm J) : ℕ :=
  wickSpinLength (σ⁻¹ * τ)

theorem wickSpinLength_inv {J : Type*} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) :
    wickSpinLength σ⁻¹ = wickSpinLength σ := by
  simp only [wickSpinLength, Equiv.Perm.support_inv, Equiv.Perm.cycleType_inv]

theorem wickSpinDistance_comm_of_perms {J : Type*} [Fintype J] [DecidableEq J] (σ τ : Equiv.Perm J) :
    wickSpinDistance σ τ = wickSpinDistance τ σ := by
  rw [wickSpinDistance, wickSpinDistance, ← wickSpinLength_inv (σ⁻¹ * τ), mul_inv_rev, inv_inv]

theorem wickSpinDistance_le_three : ∀ σ τ : WickSpin, wickSpinDistance σ τ ≤ 3 := by
  decide +kernel

theorem wickSpinDistance_comm : ∀ σ τ : WickSpin, wickSpinDistance σ τ = wickSpinDistance τ σ := by
  decide +kernel

theorem wickSpinLength_pos_of_mem : ∀ σ ∈ wickSpinStates, 0 < wickSpinLength σ := by
  decide +kernel

private def wickRowCount (σ : WickSpin) (k : ℕ) : ℕ :=
  (wickSpinStates.filter fun τ ↦ wickSpinDistance σ τ = k).card

private def wickRowCounts (σ : WickSpin) : ℕ × ℕ × ℕ × ℕ :=
  (wickRowCount σ 0, wickRowCount σ 1, wickRowCount σ 2, wickRowCount σ 3)

private theorem wickRowCounts_cases : ∀ σ : WickSpin, wickRowCounts σ ∈
    [(1, 5, 9, 6), (1, 5, 10, 5), (1, 4, 10, 6), (1, 6, 9, 5), (1, 6, 10, 4),
      (0, 4, 11, 6), (0, 5, 10, 6)] := by
  decide +kernel

private theorem wickRowCounts_max_attained :
    ∃ σ ∈ wickSpinStates, wickRowCounts σ = (1, 6, 10, 4) := by
  decide +kernel

/-- Internal edge weight in a permutation sum with any finite set of copies. -/
noncomputable def wickSpinEdgeWeight {J : Type*} [Fintype J] [DecidableEq J] (d : ℝ)
    (σ τ : Equiv.Perm J) : ℝ :=
  (d⁻¹) ^ wickSpinDistance σ τ

theorem wickSpinEdgeWeight_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    {d : ℝ} (hd : 0 ≤ d) (σ τ : Equiv.Perm J) :
    0 ≤ wickSpinEdgeWeight d σ τ := by unfold wickSpinEdgeWeight; positivity

theorem wickSpinEdgeWeight_le_one {J : Type*} [Fintype J] [DecidableEq J]
    {d : ℝ} (hd : 1 ≤ d) (σ τ : Equiv.Perm J) :
    wickSpinEdgeWeight d σ τ ≤ 1 :=
  pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)

private theorem wickSpinRow_eq (d : ℝ) (σ : WickSpin) :
    (∑ τ ∈ wickSpinStates, wickSpinEdgeWeight d σ τ) =
      (wickRowCount σ 0 : ℝ) + wickRowCount σ 1 * d⁻¹ + wickRowCount σ 2 * (d⁻¹) ^ 2 +
        wickRowCount σ 3 * (d⁻¹) ^ 3 := by
  have hmaps : ∀ τ ∈ wickSpinStates, wickSpinDistance σ τ ∈ Finset.range 4 :=
    fun τ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (wickSpinDistance_le_three σ τ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hf (k : ℕ) : (∑ τ ∈ wickSpinStates with wickSpinDistance σ τ = k, wickSpinEdgeWeight d σ τ) =
      wickRowCount σ k * (d⁻¹) ^ k := by
    rw [wickRowCount, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun τ hτ ↦ by
      rw [wickSpinEdgeWeight, (Finset.mem_filter.mp hτ).2]
  simp_rw [hf]
  simp [Finset.sum_range_succ]

/-- The 21-state row bound of Proposition `ext:prop:obs`. It holds also for
an unrestricted predecessor state at the root. -/
theorem wickSpinRow_le {d : ℝ} (hd : 1 ≤ d) (σ : WickSpin) :
    (∑ τ ∈ wickSpinStates, wickSpinEdgeWeight d σ τ) ≤ spinCharge d := by
  let t := d⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (zero_le_one.trans hd)
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ hd
  have h21 : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have h32 : t ^ 3 ≤ t ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
  have hmain :
      ((wickRowCounts σ).1 : ℝ) + (wickRowCounts σ).2.1 * t +
        (wickRowCounts σ).2.2.1 * t ^ 2 + (wickRowCounts σ).2.2.2 * t ^ 3 ≤
        1 + 6 * t + 10 * t ^ 2 + 4 * t ^ 3 := by
    have hr := wickRowCounts_cases σ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr <;>
      rw [hr] <;> norm_num <;> nlinarith only [ht₁, h21, h32]
  rw [wickSpinRow_eq]
  simpa only [wickRowCounts, t, spinCharge, div_eq_mul_inv, ← inv_pow] using hmain

/-- A double transposition reaches the row bound. -/
theorem wickSpinRow_attains (d : ℝ) :
    ∃ σ ∈ wickSpinStates, (∑ τ ∈ wickSpinStates, wickSpinEdgeWeight d σ τ) = spinCharge d := by
  obtain ⟨σ, hσ, hrow⟩ := wickRowCounts_max_attained
  refine ⟨σ, hσ, ?_⟩
  rw [wickSpinRow_eq]
  have h := congrArg (fun row : ℕ × ℕ × ℕ × ℕ ↦
    (row.1 : ℝ) + row.2.1 * d⁻¹ + row.2.2.1 * (d⁻¹) ^ 2 + row.2.2.2 * (d⁻¹) ^ 3) hrow
  simpa [wickRowCounts, spinCharge, div_eq_mul_inv, inv_pow] using h

/-- Two predecessor edges have cost `K(d²)` by Cauchy–Schwarz. -/
theorem wickSpinTwoPredecessors_le {d : ℝ} (hd : 1 ≤ d) (σ υ : WickSpin) :
    (∑ τ ∈ wickSpinStates, wickSpinEdgeWeight d σ τ * wickSpinEdgeWeight d υ τ) ≤
      spinCharge (d ^ 2) := by
  have hd₂ : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have hsq (a b : WickSpin) : wickSpinEdgeWeight d a b ^ 2 = wickSpinEdgeWeight (d ^ 2) a b := by
    unfold wickSpinEdgeWeight
    simp only [← inv_pow, ← pow_mul]
    rw [Nat.mul_comm]
  have hsum (a : WickSpin) : (∑ τ ∈ wickSpinStates, wickSpinEdgeWeight d a τ ^ 2) ≤ spinCharge (d ^ 2) := by
    simp_rw [hsq]
    exact wickSpinRow_le hd₂ a
  have hcharge : 0 ≤ spinCharge (d ^ 2) := by unfold spinCharge; positivity
  refine (Real.sum_mul_le_sqrt_mul_sqrt wickSpinStates (wickSpinEdgeWeight d σ)
    (wickSpinEdgeWeight d υ)).trans ?_
  calc
    _ ≤ Real.sqrt (spinCharge (d ^ 2)) * Real.sqrt (spinCharge (d ^ 2)) :=
      mul_le_mul (Real.sqrt_le_sqrt (hsum σ)) (Real.sqrt_le_sqrt (hsum υ))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hcharge

/-- A boundary edge connects to the identity spin. Each moved spin contributes at most `d⁻¹`. -/
theorem wickSpinBoundaryWeight_le {d : ℝ} (hd : 1 ≤ d) {σ : WickSpin}
    (hσ : 0 < wickSpinLength σ) : wickSpinEdgeWeight d σ 1 ≤ d⁻¹ := by
  rw [wickSpinEdgeWeight, wickSpinDistance_comm σ 1, wickSpinDistance, inv_one, one_mul]
  simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hd))
    (inv_le_one_of_one_le₀ hd) hσ

/-- A boundary bond against the identity pays one inverse factor per required transposition. -/
theorem wickSpinBoundaryWeight_le_of_length {J : Type*} [Fintype J] [DecidableEq J] {d : ℝ}
    (hd : 1 ≤ d) {σ : Equiv.Perm J} {k : ℕ} (hk : k ≤ wickSpinLength σ) :
    wickSpinEdgeWeight d σ 1 ≤ (d⁻¹) ^ k := by
  rw [wickSpinEdgeWeight, wickSpinDistance_comm_of_perms σ 1, wickSpinDistance, inv_one, one_mul]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd) hk

end PEPSProofs.ReadoutBorn

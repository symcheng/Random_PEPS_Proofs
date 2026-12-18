import PEPSProofs.LowCornerTypes
import PEPSProofs.CheckerboardWardFour

/-! Two- and four-copy Haar projections for fd:thm:lowcorner.
The uncentred double swap suffices here because the signal entering
the calculation is traceless. -/

open Matrix PermutationRepresentation TensorPower
open PEPSProofs.ReadoutBorn
noncomputable section

namespace PEPSProofs.LowCorner

abbrev Leg (D p : ℕ) := Fin D × Fin p
abbrev Perm4 := Equiv.Perm (Fin 4)

/-- The selected second-moment coefficient f(1,0). -/
def fOne (D p : ℕ) : ℝ :=
  p * ((D : ℝ) ^ 2 - 1) / (((D : ℝ) * p) ^ 2 - 1)

def beta (D : ℕ) : ℝ :=
  if D = 2 then 35 / 81 else if D = 3 then 5 / 9 else 29 / 55

def bTwo (D : ℕ) : ℝ :=
  if D = 2 then 5 / 42 else if D = 3 then 11 / 42 else 39 / 154

def bFour (D : ℕ) : ℝ :=
  if D = 4 then -4 / 231 else -1 / 21

private def den (D : ℕ) := if D = 4 then 3696 else 1260

/-- Numerators in the permutation Gram basis, indexed by the first
three images. The fourth image is forced. -/
private def row (D : ℕ) (σ : Perm4) : ℤ :=
  match (σ 0).val, (σ 1).val, (σ 2).val with
  | 0, 1, 2 => if D = 2 then 266 else if D = 3 then 86 else 136
  | 0, 1, 3 | 1, 0, 2 => if D = 4 then 334 else 146
  | 0, 2, 1 | 0, 3, 2 | 1, 2, 3 | 1, 3, 0
  | 2, 0, 3 | 2, 1, 0 | 3, 0, 1 | 3, 1, 2 => -7
  | 0, 2, 3 | 0, 3, 1 | 1, 2, 0 | 1, 3, 2
  | 2, 0, 1 | 2, 1, 3 | 3, 0, 2 | 3, 1, 0 => if D = 4 then 4 else 5
  | 1, 0, 3 => if D = 2 then 86 else if D = 3 then 266 else 840
  | 2, 3, 0 | 3, 2, 1 => if D = 4 then 48 else 32
  | 2, 3, 1 | 3, 2, 0 => if D = 4 then -18 else -16
  | _, _, _ => 0

variable {D p : ℕ}

set_option maxHeartbeats 3000000 in
private theorem gram_equations (h : Pair D p) (π : Perm4) :
    (∑ σ, row D σ * ((D : ℤ) * p) ^ cbWardCount (π⁻¹ * σ)) =
      (den D : ℤ) * ((D : ℤ) ^ cbWardCount (π⁻¹ * cbWardAll4) * p ^ cbWardCount π) := by
  revert π
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

def fourCoeff (D : ℕ) (σ : Perm4) : ℂ := (row D σ : ℂ) / den D

theorem four_twirl (h : Pair D p) :
    unitaryTwirl (cbWardLegOperator (Fin D) (Fin p) cbWardAll4) =
      ∑ σ, fourCoeff D σ • permOp (copyPerm (Leg D p) 4) σ := by
  have hk : 4 ≤ Fintype.card (Leg D p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact le_trans (by decide : 4 ≤ 6) h.bounds.2.2.2
  apply (cbWard_twirl_iff hk _ _).mp
  intro π
  simp only [cbWard_leg_rhs, cbWard_cycle_trace, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, cbWard_cycles_count, fourCoeff, div_mul_eq_mul_div, ← Finset.sum_div]
  have he := congrArg (fun z : ℤ ↦ (z : ℂ)) (gram_equations h π)
  push_cast at he
  have hd : (den D : ℂ) ≠ 0 := by unfold den; split <;> norm_num
  rw [he]
  field_simp

/-- Code 0 discards all permutations with a fixed point. Codes 2 and 4
encode the remaining cycle lengths. -/
def cycleCode (σ : Perm4) : ℕ :=
  if ∃ i, σ i = i then 0 else if σ * σ = 1 then 2 else 4

private theorem class_sums (h : Pair D p) :
    (∑ σ, if cycleCode σ = 2 then row D σ else 0) =
      (if D = 2 then 150 else if D = 3 then 330 else 936) ∧
    (∑ σ, if cycleCode σ = 4 then row D σ else 0) =
      (if D = 4 then -64 else -60) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem four_coeff_sums (h : Pair D p) :
    (∑ σ, if cycleCode σ = 2 then fourCoeff D σ else 0) = (bTwo D : ℂ) ∧
    (∑ σ, if cycleCode σ = 4 then fourCoeff D σ else 0) = (bFour D : ℂ) := by
  have hc (j : ℕ) : (∑ σ, if cycleCode σ = j then fourCoeff D σ else 0) =
      ((∑ σ, if cycleCode σ = j then row D σ else 0 : ℤ) : ℂ) / den D := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split <;> simp [fourCoeff]
  rw [hc 2, hc 4, (class_sums h).1, (class_sums h).2]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [den, bTwo, bFour]

def identityWeight (D p : ℕ) : ℝ :=
  D * ((p : ℝ) ^ 2 - 1) / (((D : ℝ) * p) ^ 2 - 1)

private def pairCoeff (D p : ℕ) (σ : Equiv.Perm (Fin 2)) : ℂ :=
  if σ = 1 then identityWeight D p else fOne D p

theorem two_twirl (h : Pair D p) :
    unitaryTwirl (cbWardLegOperator (Fin D) (Fin p) cbWardPair) =
      (identityWeight D p : ℂ) • (1 : Matrix (Fin 2 → Leg D p) (Fin 2 → Leg D p) ℂ) +
        (fOne D p : ℂ) • permOp (copyPerm (Leg D p) 2) cbWardPair := by
  have hk : 2 ≤ Fintype.card (Leg D p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact le_trans (by decide : 2 ≤ 6) h.bounds.2.2.2
  have hne : cbWardPair ≠ 1 := by decide
  have hinv : cbWardPair⁻¹ = cbWardPair := by decide
  have hsq : cbWardPair * cbWardPair = 1 := by decide
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({cbWardPair} : Finset _) := by decide
  have hs : cbWardTwirlSystem (cbWardLegOperator (Fin D) (Fin p) cbWardPair) (pairCoeff D p) := by
    intro π
    have hπ : π = 1 ∨ π = cbWardPair := by
      simpa only [cbWard_pair_univ, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ π
    simp only [cbWard_leg_rhs, cbWard_cycle_trace, Fintype.card_prod, Fintype.card_fin]
    rcases hπ with rfl | rfl <;>
      simp only [cbWard_pair_univ, Finset.sum_insert hnot, Finset.sum_singleton, pairCoeff,
        ↓reduceIte, ite_eq_right hne, hinv, inv_one, one_mul, mul_one, hsq,
        cbWard_pair_cycles.1, cbWard_pair_cycles.2] <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [identityWeight, fOne]
  rw [(cbWard_twirl_iff hk _ _).mp hs, cbWard_pair_univ, Finset.sum_insert hnot,
    Finset.sum_singleton, map_one]
  simp only [pairCoeff, ↓reduceIte, ite_eq_right hne]

end PEPSProofs.LowCorner

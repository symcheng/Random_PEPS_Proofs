import PEPSProofs.CheckerboardEightFaces
import PEPSProofs.CheckerboardEightNeighborhood
import PEPSProofs.CheckerboardEightDimerTorus
import PEPSProofs.CheckerboardEightPrice

/-! Charged vertices of the entire closed neighborhood, its leaves and the
true support degrees. The color is evaluated at the center of the window. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def inside (w : ReadoutEightWindow) : ℤ := if w 4 = 2 then 0 else 1

def tip (w : ReadoutEightWindow) : ℤ :=
  if readoutEightWindowNeighborCount w 2 = 3 then inside w else 0

def allowed (c : Fin 2) : ℤ := if c = 0 then 1 else 0

def localDegree (w : ReadoutEightWindow) : ℕ := (readoutEightWindowNeighborCount w 1).toNat

def localSpin (c : Fin 2) (w : ReadoutEightWindow) : ℝ :=
  (readoutEightWindowOccupied w : ℝ) * cost c (localDegree w) +
    (premium - Real.log 8) * readoutEightWindowBoundary w / 2

theorem window_degree (S : Finset TV) (x : TV) :
    localDegree (readoutEightTorusWord S x) = supportDegree Γ S x := by
  rw [localDegree, CheckerboardNine.neighbor_count, Int.toNat_natCast, supportDegree]
  congr 1
  ext y
  simp [and_comm]

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem split_count (he : 2 ∣ L) (phase : ZMod 2) (A : Finset TV) (f : TV → ℤ)
    (hf : ∀ x, f x = if x ∈ A then 1 else 0) :
    (∑ x, (f x : ℝ)) = A.card ∧
      ∑ x, (f x : ℝ) * allowed (color he phase x) = ((A ∩ permitted he phase).card : ℝ) := by
  have ha (x : TV) : (allowed (color he phase x) : ℝ) =
      if x ∈ permitted he phase then 1 else 0 := by
    cases h : checkerboardSevenBlack he phase x <;> simp [allowed, color, permitted, h]
  constructor
  · simp [hf]
  have hc : (∑ x, if x ∈ A ∩ permitted he phase then (1 : ℝ) else 0) =
      ((A ∩ permitted he phase).card : ℝ) := by rw [Fintype.sum_ite_mem]; simp
  rw [← hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hf, ha, hx]

omit [Fact (2 < L)] in
theorem inside_center (S : Finset TV) (x : TV) :
    inside (readoutEightTorusWord S x) =
      if x ∈ closedSupportNeighborhood Γ S then 1 else 0 := by
  simp [inside, readoutEightTorusWord]

theorem tip_center (S : Finset TV) (x : TV) :
    tip (readoutEightTorusWord S x) =
      if x ∈ leaves Γ (closedSupportNeighborhood Γ S) then 1 else 0 := by
  have hf := CheckerboardNine.free_neighbors S x
  simp only [tip, hf, inside_center, leaves, Finset.mem_filter]
  split_ifs <;> first | rfl | tauto

theorem sum_localSpin (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    ∑ x, localSpin (color he phase x) (readoutEightTorusWord S x) =
      totalCost he phase S + (premium - Real.log 8) * supportBoundaryCount Γ S / 2 := by
  simp only [localSpin, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, window_degree]
  rw [← Int.cast_sum, CheckerboardNine.sum_boundary, Int.cast_natCast, totalCost,
    ← Fintype.sum_ite_mem S]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [readoutEightWindowOccupied, readoutEightTorusWord, hx]

def localCore (c : Fin 2) (w : ReadoutEightWindow) : ℝ :=
  (910567 * (inside w : ℝ) + 139423 * ((inside w : ℝ) * allowed c) -
    226113 * localEdges w) / 10000000 +
  (tip w : ℝ) * leafLog + ((tip w : ℝ) * allowed c) * premiumLog

theorem sum_localCore (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    ∑ x, localCore (color he phase x) (readoutEightTorusWord S x) =
      neighborhoodLog Γ (permitted he phase) (closedSupportNeighborhood Γ S) := by
  have hW := split_count he phase _ (fun x ↦ inside (readoutEightTorusWord S x)) (inside_center S)
  have hT := split_count he phase _ (fun x ↦ tip (readoutEightTorusWord S x)) (tip_center S)
  simp only [localCore, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.mul_sum, hW.1, hW.2, hT.1, hT.2, sum_localEdges]
  unfold neighborhoodLog totalLog logFee
  ring

/-- Return the allowances already included in the spin and in every nonleaf. -/
def localArea (w : ReadoutEightWindow) : ℝ :=
  (-154838 + 10) * (readoutEightWindowOccupied w : ℝ) / 10000000 +
    ((inside w : ℝ) - tip w) / 1000000

theorem area_bound (S : Finset TV) :
    (∑ x, localArea (readoutEightTorusWord S x)) + S.card * (25 / 1000000 : ℝ) ≤
      area * S.card := by
  have hi : (∑ x, (inside (readoutEightTorusWord S x) : ℝ)) =
      (closedSupportNeighborhood Γ S).card := by simp [inside_center]
  have ht : 0 ≤ ∑ x, (tip (readoutEightTorusWord S x) : ℝ) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [tip_center]
    split <;> norm_num
  have hw : ((closedSupportNeighborhood Γ S).card : ℝ) ≤ 5 * S.card := by
    exact_mod_cast closedSupportNeighborhood_card_le_five_mul Γ S torus_degree_four
  simp only [localArea, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hi, area]
  rw [← Int.cast_sum, CheckerboardNine.sum_occupied, Int.cast_natCast]
  linarith only [hw, ht]

end PEPSProofs.ReadoutBorn.CheckerboardEight

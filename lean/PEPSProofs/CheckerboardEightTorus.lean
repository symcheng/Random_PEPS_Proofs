import PEPSProofs.CheckerboardEightFields
import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! Two alternating colors on the full torus. Omitted interior edges cost
at most one extra predecessor charge each. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)

theorem extra_bounds : 1 ≤ extra ∧ extra ≤ 2 := by
  constructor
  · rw [extra, Real.one_le_exp_iff]
    norm_num [premium, scale]
  rw [extra, ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  norm_num [premium, scale]
  linarith [Real.log_two_gt_d9]

theorem seam {n L k b m : ℕ} (hL : 0 < L) (h : 2 * m + b = 2 * k + 4)
    (hk : (2 * k + 4) * L ≤ b * L + 4 * n) :
    (4096 : ℝ) ^ m * extra ^ k ≤ extra ^ ((b : ℝ) / 2) * 8192 ^ (2 * (n : ℝ) / L) := by
  have he : 0 < extra := zero_lt_one.trans_le extra_bounds.1
  have hcut : m * L ≤ 2 * n := by
    rw [← h, Nat.add_mul, Nat.mul_assoc] at hk
    omega
  have hp : extra ^ k ≤ extra ^ ((b : ℝ) / 2) * 2 ^ m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he.le extra_bounds.2 m) (by positivity))
    rw [← Real.rpow_natCast, ← Real.rpow_natCast extra m, ← Real.rpow_add he]
    apply Real.rpow_le_rpow_of_exponent_le extra_bounds.1
    have h' : 2 * (m : ℝ) + b = 2 * k + 4 := by exact_mod_cast h
    linarith
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (4096 : ℝ) ^ m)).trans ?_
  rw [mul_left_comm, ← mul_pow, show (4096 : ℝ) * 2 = 8192 by norm_num, ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (le_div_iff₀ (by positivity : 0 < (L : ℝ))).mpr (by exact_mod_cast hcut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def color (he : 2 ∣ L) (phase : ZMod 2) (v : TV) : Fin 2 :=
  if checkerboardSevenBlack he phase v then 0 else 1

omit [Fact (2 < L)] [LinearOrder TV] in
theorem opposite (he : 2 ∣ L) (phase : ZMod 2) (x y : TV) (hadj : (Γ).Adj x y) :
    color he phase y = 1 - color he phase x := by
  have h := checkerboardSevenBlack_adj he phase hadj
  unfold color
  cases hx : checkerboardSevenBlack he phase x <;>
    cases hy : checkerboardSevenBlack he phase y <;> simp [hx, hy] at h ⊢

omit [LinearOrder TV] in
theorem degree_le (S : Finset TV) (x : TV) : supportDegree Γ S x ≤ 4 := by
  rw [← torus_degree_four x, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro y hy
  exact ((Γ).mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2

theorem torus_fields (ht : Checked) {d : ℝ} (hd : 8 ≤ d)
    (he : 2 ∣ L) (phase : ZMod 2) (K : Finset TV) (a : K → Fin 2)
    (hK : ∀ x ∈ K, color he phase x = 0) (S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    let b := supportBoundaryCount Γ S
    (∑ σ ∈ wickSupportFields S,
      (∏ x, (bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹ ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight Γ d σ) ≤
      21 * (d⁻¹ ^ b * (extra ^ ((b : ℝ) / 2) * 8192 ^ (2 * (S.card : ℝ) / L)) *
        ∏ x ∈ S, base (color he phase x) (supportDegree Γ S x)) := by
  intro b
  obtain ⟨J, dec, k, hJ, order, hk⟩ := torus_rootedDeletionPeeling S ⟨v, hv⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have hEq : TNLean.PEPS.instDecidableEqTorusVertex L L = (fun a b : TV ↦ LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  have ho : @RootedPeeling TV LinearOrder.toDecidableEq J dec v S k :=
    (congrArg (fun f ↦ @RootedPeeling TV f J dec v S k) hEq) ▸ order
  have hc := twice_wickLostInteriorEdges_add_boundary hJ hdeg ho
  have hb := congrArg (fun f : DecidableEq TV ↦ @supportBoundaryCount TV _ f Γ _ S) hEq
  rw [hb] at hk
  refine (field_sum ht hd hJ S K (degree_le S) hdeg a (color he phase) hK
    (opposite he phase) hvK ho).trans ?_
  dsimp only [b]
  rw [hb]
  let _ : DecidableEq TV := LinearOrder.toDecidableEq
  have hp : 0 ≤ ∏ x ∈ S, base (color he phase x) (supportDegree Γ S x) :=
    Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (seam (NeZero.pos L) hc hk) (by positivity)) hp) (by norm_num))
  ac_rfl

end PEPSProofs.ReadoutBorn.CheckerboardEight

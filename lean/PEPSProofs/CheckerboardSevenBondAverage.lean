import PEPSProofs.CheckerboardSevenBondPacking

/-! Uniform averaging of the packing bound over translations and orientations. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable {J I : Type*} [Fintype J] [Nonempty J] [Fintype I]

theorem exp_average (f : J → ℝ) (g : ℝ) (hg : Fintype.card J * g ≤ ∑ j, f j) :
    Fintype.card J * Real.exp g ≤ ∑ j, Real.exp (f j) := by
  have hc : 0 < (Fintype.card J : ℝ) := by positivity
  have hs : ∑ _ : J, (Fintype.card J : ℝ)⁻¹ = 1 := by
    simp [hc.ne']
  have hm := convexOn_exp.map_sum_le (fun _ _ ↦ (inv_pos.mpr hc).le) hs
    (fun j _ ↦ Set.mem_univ (f j))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hm
  exact (le_inv_mul_iff₀ hc).mp
    ((Real.exp_le_exp.mpr ((le_inv_mul_iff₀ hc).mpr hg)).trans hm)

theorem average_mass (f : J → I → ℝ) (g : I → ℝ) (M : ℝ)
    (hf : ∀ j, ∑ i, Real.exp (f j i) ≤ M)
    (hg : ∀ i, Fintype.card J * g i ≤ ∑ j, f j i) :
    ∑ i, Real.exp (g i) ≤ M := by
  have hc : 0 < (Fintype.card J : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hc
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ exp_average (fun j ↦ f j i) (g i) (hg i)).trans ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hf j)

theorem strip_extent {h l : ℕ} (hh : 1 ≤ h ∧ h ≤ 3) (hl : 0 < l) :
    ((l / h + 1 : ℕ) : ℝ) ≤ 2 * l ∧ (l : ℝ) ≤ ((l / h + 1 : ℕ) : ℝ) * h ∧
      ((l / h + 1 : ℕ) : ℝ) * h ≤ (l : ℝ) + 3 := by
  have h1 := Nat.div_le_self l h
  have h2 := Nat.mod_lt l hh.1
  have h3 := Nat.div_add_mod l h
  have h4 : (l / h + 1) * h = h * (l / h) + h := by ring
  exact_mod_cast (show l / h + 1 ≤ 2 * l ∧ l ≤ (l / h + 1) * h ∧
    (l / h + 1) * h ≤ l + 3 by omega)

theorem seam_estimate {s g m l h B : ℝ} (hl : 0 < l) (hb : 0 ≤ B)
    (hm : 0 ≤ m) (hml : m ≤ 2 * l) (hlo : l ≤ m * h) (hhi : m * h ≤ l + 3)
    (hs : -B ≤ s) (hg : s ≤ g) :
    l * l * (g - 5 * B / l) ≤ m * (s + l * (h * g)) := by
  have h1 := mul_le_mul_of_nonneg_left hs hm
  have h2 := mul_le_mul_of_nonneg_left (hs.trans hg)
    (mul_nonneg hl.le (sub_nonneg.mpr hlo))
  have h3 := mul_le_mul_of_nonneg_right hml hb
  have h4 := mul_le_mul_of_nonneg_right hhi (mul_nonneg hl.le hb)
  rw [show l * l * (g - 5 * B / l) = l * l * g - 5 * l * B by field_simp]
  linarith only [h1, h2, h3, h4]

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow

variable {h : ℕ} (p : StripKernel h) (he : 2 ∣ L) (phase : ZMod 2) (d : Bool)

def directionLog (S : Finset TV) := ∑ x, siteLog p he phase d x S

omit [Fact (2 < L)] in
theorem translated_lower {K : ℝ} (hb : KernelBudget p K) (S : Finset TV) :
    Fintype.card TV * (directionLog p he phase d S - 125 * K * S.card / L) ≤
      ∑ a, packingLog p he phase d K a S := by
  have hl : 0 < L := NeZero.pos L
  obtain ⟨hml,hlo,hhi⟩ := strip_extent p.height hl
  rw [packing_total, show Fintype.card TV = L * L by simp [TorusVertex], Nat.cast_mul,
    show 125 * K * S.card = 5 * (25 * K * S.card) by ring]
  exact seam_estimate (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hb.nonneg)
    (by positivity)) (by positivity) hml hlo hhi (seam_lower hb.nonneg S)
    (seam_le_log p he phase d hb S)

omit [Fact (2 < L)] in
theorem direction_mass {K : ℝ} (hb : KernelBudget p K) (v : TV) (n : ℕ) :
    (∑ S : RootedTorusSupport v n, Real.exp (directionLog p he phase d S.val)) ≤
      (Real.exp (125 * K) ^ ((L : ℝ)⁻¹)) ^ n := by
  have hm : (∑ S : RootedTorusSupport v n,
      Real.exp (directionLog p he phase d S.val - 125 * K * n / L)) ≤ 1 := by
    apply average_mass (fun a (S : RootedTorusSupport v n) ↦ packingLog p he phase d K a S.val)
      _ _ (fun a ↦ packing_sum p he phase d hb a v n)
    intro S
    simpa only [S.property.2.1] using translated_lower p he phase d hb S.val
  simp only [Real.exp_sub, ← Finset.sum_div] at hm
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul,
    show (n : ℝ) * (125 * K * (L : ℝ)⁻¹) = 125 * K * n / L by ring]
  exact (div_le_one (Real.exp_pos _)).mp hm

end PEPSProofs.ReadoutBorn.CheckerboardSeven

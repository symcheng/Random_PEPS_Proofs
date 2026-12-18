import PEPSProofs.CheckerboardSevenBondCharge

/-! Remove the distinguished black root from the D=7 spin price and
express the remaining cost by the degree and boundary statistics of a support. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def spinSum (c : TV → Bool) (S : Finset TV) : ℝ :=
  ∑ x ∈ S, (spinDual (c x) (supportDegree Γ S x) : ℝ) / 10000000

def boundaryLog (S : Finset TV) : ℝ :=
  (437358 / 10000000 - Real.log 7) * (supportBoundaryCount Γ S : ℝ) / 2

def spinSeam : ℝ := oneRate * seamMax

def rootPrice : ℝ := (16 * 37577 * 7 ^ 8 : ℝ) ^ (1 / 4 : ℝ)

theorem spinSeam_one : 1 ≤ spinSeam :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) seamMax_ge

theorem exterior_degree (S : Finset TV) (x : TV) :
    4 - supportDegree Γ S x = ((Γ).neighborFinset x \ S).card := by
  have he : S.filter ((Γ).Adj x) = (Γ).neighborFinset x ∩ S := by
    ext y
    simp [and_comm]
  rw [supportDegree, he, ← torus_degree_four x, ← SimpleGraph.card_neighborFinset_eq_degree]
  have := Finset.card_sdiff_add_card_inter ((Γ).neighborFinset x) S
  omega

theorem liftLog (b : Bool) (d : ℕ) :
    Real.log (liftRate b d) =
      4 * ((spinDual b d : ℝ) / 10000000 + 1 / 1000000) -
      2 * (↑(4 - d) : ℝ) * Real.log 7 := by
  unfold liftRate
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, Real.log_exp]
  push_cast
  ring

theorem log_all_sites (S : Finset TV) (c : TV → Bool) :
    Real.log (∏ x ∈ S, liftRate (c x) (supportDegree Γ S x)) =
      4 * (spinSum c S + S.card / 1000000) -
        2 * (supportBoundaryCount Γ S : ℝ) * Real.log 7 := by
  rw [Real.log_prod (fun x _ ↦ by unfold liftRate; positivity)]
  simp only [liftLog, exterior_degree, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    spinSum, supportBoundaryCount, Nat.cast_sum]
  ring

theorem black_root_log {d : ℕ} (hd : d ≤ 4) :
    -(8 * Real.log 7) ≤ Real.log (liftRate false d) := by
  have dual : ∀ i : Fin 5, 0 ≤ spinDual false i.val := by decide
  have hn : 0 ≤ (spinDual false d : ℝ) := by exact_mod_cast dual ⟨d, by omega⟩
  have he : (↑(4 - d) : ℝ) ≤ 4 := by exact_mod_cast (Nat.sub_le 4 d)
  rw [liftLog]
  linarith only [hn, mul_le_mul_of_nonneg_right he (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7))]

theorem log_without_root (S : Finset TV) (c : TV → Bool) (v : TV) (hv : v ∈ S)
    (hb : c v = false) :
    Real.log (∏ x ∈ S.erase v, liftRate (c x) (supportDegree Γ S x)) ≤
      8 * Real.log 7 + 4 * (spinSum c S + S.card / 1000000) -
        2 * (supportBoundaryCount Γ S : ℝ) * Real.log 7 := by
  have h := log_all_sites S c
  rw [← Finset.mul_prod_erase S (fun x ↦ liftRate (c x) (supportDegree Γ S x)) hv,
    Real.log_mul (by unfold liftRate; positivity)
      (ne_of_gt (Finset.prod_pos fun x _ ↦ by unfold liftRate; positivity)), hb] at h
  linarith only [h, black_root_log (opened_degree S Γ le_rfl v)]

theorem log_floors (b n l : ℕ) (hl : 0 < l) :
    Real.log (oneRate ^ (b / 2) * spinSeam ^ (2 * n / l)) ≤
      2 * (437358 / 10000000) * b + 4 * Real.log spinSeam * (n / (l : ℝ)) := by
  have h₁ : 0 < oneRate := Real.exp_pos _
  have h₂ := zero_lt_one.trans_le spinSeam_one
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, oneRate,
    Real.log_exp]
  have hb : (↑(b / 2) : ℝ) * 2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 2
  have hn : (↑(2 * n / l) : ℝ) ≤ 4 * (n / (l : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < l)]
    exact_mod_cast (Nat.div_mul_le_self (2 * n) l).trans (by omega : 2 * n ≤ 4 * n)
  linarith only [hb, mul_le_mul_of_nonneg_left hn (Real.log_nonneg spinSeam_one)]

omit [Fact (2 < L)] in
theorem torusPrice_pos (S : Finset TV) (v : TV) (c : TV → Bool) :
    0 < torusPrice S v c := by
  have h₁ : 0 < oneRate := Real.exp_pos _
  have h₂ : 0 < seamMax := zero_lt_one.trans_le seamMax_ge
  have hp : 0 < ∏ x ∈ S.erase v, liftRate (c x) (supportDegree Γ S x) :=
    Finset.prod_pos fun x _ ↦ by unfold liftRate; positivity
  unfold torusPrice
  positivity

theorem torusPrice_quarter (S : Finset TV) (v : TV) (c : TV → Bool)
    (hv : v ∈ S) (hb : c v = false) :
    torusPrice S v c ^ (1 / 4 : ℝ) ≤
      rootPrice * spinSeam ^ (S.card / (L : ℝ)) *
        Real.exp (spinSum c S + boundaryLog S + S.card / 1000000) := by
  have h₁ : 0 < oneRate := Real.exp_pos _
  have h₂ := zero_lt_one.trans_le spinSeam_one
  have hp : 0 < ∏ x ∈ S.erase v, liftRate (c x) (supportDegree Γ S x) :=
    Finset.prod_pos fun x _ ↦ by unfold liftRate; positivity
  rw [Real.rpow_def_of_pos (torusPrice_pos S v c), rootPrice,
    Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos h₂,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold torusPrice boundaryLog
  rw [show oneRate * seamMax = spinSeam from rfl]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity : (16 : ℝ) * 37577 ≠ 0) (by positivity),
    Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  push_cast
  linarith only [log_without_root S c v hv hb, log_floors (supportBoundaryCount Γ S) S.card L
    (NeZero.pos L)]

end PEPSProofs.ReadoutBorn.CheckerboardSeven

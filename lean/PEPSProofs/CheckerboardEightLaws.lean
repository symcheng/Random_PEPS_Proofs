import PEPSProofs.CheckerboardEightBernoulli
import PEPSProofs.CheckerboardEightPolygons
import PEPSProofs.CheckerboardSevenSupportGeometry
import PEPSProofs.ReadoutDeletionEightShapeSum

/-! The four interpolation weights of the sampling row, in order: fair sites,
checkerboard sites, and polygons with hole weights 7/10 and 3/4. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def exponent : Fin 4 → ℝ :=
  ![883175 / 10000000, 268455 / 10000000, 5333746 / 10000000, 3514624 / 10000000]

def bias (he : 2 ∣ L) (phase : ZMod 2) (x : TV) : ℝ :=
  if checkerboardSevenBlack he phase x then 7 / 10 else 19 / 40

def lawMass (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : Fin 4 → ℝ :=
  ![siteMass Γ (fun _ ↦ 1 / 2) S, siteMass Γ (bias he phase) S,
    polygon (7 / 10) S, polygon (3 / 4) S]

def mixture (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  ∏ i, lawMass he phase S i ^ exponent i

theorem exponents : (∀ i, 0 ≤ exponent i) ∧ ∑ i, exponent i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [exponent]
  norm_num [exponent, Fin.sum_univ_succ]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem bias_bounds (he : 2 ∣ L) (phase : ZMod 2) (x : TV) :
    bias he phase x ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold bias
  split <;> norm_num

omit [Fact (2 < L)] in
theorem law_pos (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) (i : Fin 4) :
    0 < lawMass he phase S i := by
  have hp (q : TV → ℝ) (hq : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1) :
      0 < siteMass Γ q S :=
    mul_pos (Finset.prod_pos fun x _ ↦ (hq x).1)
      (Finset.prod_pos fun x _ ↦ sub_pos.mpr (hq x).2)
  fin_cases i
  · exact hp (fun _ ↦ 1 / 2) (by intro x; norm_num)
  · exact hp _ (bias_bounds he phase)
  · change 0 < polygon (7 / 10) S
    unfold polygon readoutEightPolygonMass
    positivity
  · change 0 < polygon (3 / 4) S
    unfold polygon readoutEightPolygonMass
    positivity

theorem law_bound (he : 2 ∣ L) (phase : ZMod 2) (v : TV) (n : ℕ) (i : Fin 4) :
    ∑ S : RootedTorusSupport v n, lawMass he phase S.val i ≤ envelope L n := by
  fin_cases i
  · exact (site_sum v n (q := fun _ ↦ 1 / 2) (by intro x; norm_num)).trans (envelope_one _ _)
  · exact (site_sum v n (q := bias he phase)
      (fun x ↦ Set.Ioo_subset_Icc_self (bias_bounds he phase x))).trans (envelope_one _ _)
  · exact polygon_sum v n (Or.inl rfl)
  · exact polygon_sum v n (Or.inr rfl)

theorem mixture_sum (he : 2 ∣ L) (phase : ZMod 2) (v : TV) (n : ℕ) :
    ∑ S : RootedTorusSupport v n, mixture he phase S.val ≤ envelope L n := by
  exact sum_geometricMean_le_of_sum_le exponent exponents.1 exponents.2
    (fun i (S : RootedTorusSupport v n) ↦ lawMass he phase S.val i)
    (fun i S ↦ (law_pos he phase _ i).le) (zero_lt_one.trans_le (envelope_one L n))
    (law_bound he phase v n)

omit [Fact (2 < L)] in
theorem log_mixture (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    Real.exp (∑ i, exponent i * Real.log (lawMass he phase S i)) = mixture he phase S := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_def_of_pos (law_pos he phase S i), mul_comm]

end PEPSProofs.ReadoutBorn.CheckerboardEight

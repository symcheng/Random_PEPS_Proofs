import PEPSProofs.CheckerboardCurveSelection
import PEPSProofs.CheckerboardRootHaarSigned
import PEPSProofs.CheckerboardLocalMoments
import PEPSProofs.UniformFrontierCharges

/-! Haar projection onto the product traceless probes for the ordinary profiles
of fd:eq:checker6emptysite. The reference trace uses the full sample. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierTracelessBasis (Direction numberedObservable)
open CheckerboardStar

variable {a o c : ℕ} {I : Type*} [Fintype I]

def cbCurveFine {d : ℕ} [NeZero d] (a o : ℕ) (S D : Matrix I I ℂ) (g : Sample (Fin (a * d ^ o) × I)) :=
  let X := deletionRowOutput S g
  let Y := deletionRowOutput D g
  let Z := X.trace • Y - Y.trace • X
  let H (q : Fin o → Direction d) := FrontierHaar.bathLift a (numberedObservable q)
  ∫ E, (∑ q, ‖checkerboardRootHaarReadout Z (H q) E‖ ^ 2) / X.trace.re ^ 3
    ∂unitaryHaar (Fin (a * d ^ o))

theorem cbCurve_fine {d : ℕ} [NeZero d] (ho : 0 < o) (hk : 1 < a * d ^ o)
    {S D : Matrix I I ℂ} (hS : S.IsHermitian) (hD : D.IsHermitian)
    (g : Sample (Fin (a * d ^ o) × I)) :
    cbCurveFine a o S D g =
      ((a : ℝ) * ((d ^ 2 - 1 : ℕ) : ℝ) ^ o / ((↑(a * d ^ o) : ℝ) ^ 2 - 1)) * cbCurveRows S D g := by
  let X := deletionRowOutput S g
  let Y := deletionRowOutput D g
  let Z := X.trace • Y - Y.trace • X
  have ht {M : Matrix (Fin (a * d ^ o)) (Fin (a * d ^ o)) ℂ} (hm : M.IsHermitian) :
      IsSelfAdjoint M.trace := by
    change star M.trace = _
    rw [← Matrix.trace_conjTranspose, hm.eq]
  have hx := cbCurve_output_hermitian hS g
  have hy := cbCurve_output_hermitian hD g
  have hz : Z.IsHermitian := (hy.smul (ht hx)).sub (hx.smul (ht hy))
  let : NeZero (a * d ^ o) := ⟨by omega⟩
  have hq : Matrix.tracelessPart Z = Z := by
    have h : Z.trace = 0 := by
      rw [show Z = _ from rfl, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    simp [Matrix.tracelessPart, h]
  have he := (checkerboardRootHaar_numbered_probe_sum (D := d) ho hk Z Z hz hz).2
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hq] at he
  have h₀ : (Z * Z).trace.re = ‖Z‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hz.eq]
  rw [h₀] at he
  unfold cbCurveFine cbCurveRows cbCurveHessian
  dsimp only
  rw [integral_div, he, mul_div_assoc]

def cbCurveBath (m : Bool) (c : ℕ) := physicalRows m * 6 ^ c

theorem cbCurve_row_size (m : Bool) (ho : 0 < o) (c : ℕ) :
    4 < cbCurveBath m c * 6 ^ o ∧ cbCurveBath m c * 6 ^ o = rows m o c := by
  have he : cbCurveBath m c * 6 ^ o = rows m o c := by
    rw [cbCurveBath, rows, add_comm o, pow_add, mul_assoc]
  have ha : 0 < cbCurveBath m c := by
    cases m <;> simp [cbCurveBath, physicalRows]
  exact ⟨(show 4 < 6 ^ o from (by decide : 4 < 6 ^ 1).trans_le
    (Nat.pow_le_pow_right (by decide) ho)).trans_le (Nat.le_mul_of_pos_left _ ha), he⟩

theorem cbCurve_fine_haar (m : Bool) (ho : 0 < o) {S D : Matrix I I ℂ}
    (hS : S.IsHermitian) (hD : D.IsHermitian)
    (g : Sample (Fin (cbCurveBath m c * 6 ^ o) × I)) :
    cbCurveFine (cbCurveBath m c) o S D g = (haar m o c : ℝ) * cbCurveRows S D g := by
  obtain ⟨hk, he⟩ := cbCurve_row_size m ho c
  rw [cbCurve_fine ho (by omega) hS hD]
  congr 1
  rw [he, haar, ite_eq_right ho.ne']
  have hn : 1 ≤ rows m o c ^ 2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub hn]
  simp only [cbCurveBath, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- More selected rows or more rows in the common reference can only
lower the ordinary price. Keep the truncated subtractions explicit. -/
theorem HigherWard.price_antitone {k K n N : ℕ}
    (hk : 0 < k) (hk' : k ≤ K) (hn : 3 < n) (hn' : n ≤ N) :
    unconditionedPrice K N ≤ unconditionedPrice k n := by
  have hr (r : ℕ) (h : 3 < r) :
      (r : ℚ) / (r - 2 : ℕ) = 1 + 2 / ((r - 2 : ℕ) : ℚ) := by
    have hp : 0 < (r : ℚ) - 2 := by
      exact sub_pos.mpr (by exact_mod_cast (show 2 < r by omega))
    rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
    field_simp
    ring
  have h₂ : 0 < n - 2 := by omega
  have h₃ : 0 < n - 3 := by omega
  rw [unconditionedPrice, unconditionedPrice, hr n hn, hr N (by omega)]
  gcongr

theorem cbCurve_fine_integral {m : Bool} (ho : 0 < o) (hm : ¬ (m = true ∧ o = 1 ∧ c = 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S D : Matrix I I ℂ}
    (g : Ω → Sample (Fin (a * 6 ^ o) × I)) (r : Ω → ℝ)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ (haar m o c : ℝ))
    (hhaar : ∀ z, cbCurveFine a o S D (g z) = w * cbCurveRows S D (g z))
    {n : ℕ} (hk : rows m o c ≤ a * 6 ^ o) (hn : rows false o c ≤ n)
    (h : let q := fun z ↦ cbCurveRows S D (g z) / r z
         Integrable q μ ∧ (∫ z, q z ∂μ) ≤ (unconditionedPrice (a * 6 ^ o) n : ℝ) * ‖D‖ ^ 2) :
    let f := fun z ↦ cbCurveFine a o S D (g z) / r z
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ (checkerboardCurvature m o c : ℝ) * ‖D‖ ^ 2 := by
  intro f
  let q := fun z ↦ cbCurveRows S D (g z) / r z
  have he : f = fun z ↦ w * q z := by
    funext z
    unfold f q
    rw [hhaar, mul_div_assoc]
  rw [he]
  refine ⟨h.1.const_mul _, ?_⟩
  have hr (b : Bool) : 4 < rows b o c :=
    (cbCurve_row_size b ho c).1.trans_eq (cbCurve_row_size b ho c).2
  have hp := HigherWard.price_antitone ((by decide : 0 < 4).trans (hr m)) hk
    ((by decide : 3 < 4).trans (hr false)) hn
  rw [integral_const_mul, checkerboardCurvature, ite_eq_right hm, Rat.cast_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h.2 hw).trans ?_
  exact mul_le_mul hw' (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _))
    (by unfold unconditionedPrice; positivity) (hw.trans hw')

variable [DecidableEq I] {U S D : Matrix I I ℂ}

theorem cbCurve_unmeasured {p : ℕ} (hp : 2 ≤ p) (ho : 0 < o) (c : ℕ)
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let μ := law (Fin (p * 6 ^ c * 6 ^ o) × I)
    let f := fun g ↦ cbCurveFine (p * 6 ^ c) o S D g / cbCurveRead U g
    Integrable f μ ∧
      (∫ g, f g ∂μ) ≤ (checkerboardCurvature false o c : ℝ) * ‖D‖ ^ 2 := by
  obtain ⟨hk, he⟩ := cbCurve_row_size false ho c
  have hr : rows false o c ≤ p * 6 ^ c * 6 ^ o := by
    rw [← he]
    change 2 * 6 ^ c * 6 ^ o ≤ _
    gcongr
  have hk' : 4 < p * 6 ^ c * 6 ^ o := (hk.trans_eq he).trans_le hr
  have h₂ : (UniformFrontier.haar 6 2 o c : ℝ) = (haar false o c : ℝ) := by
    have hn : 1 ≤ rows false o c ^ 2 :=
      Nat.one_le_pow _ _ (by have := hk.trans_eq he; omega)
    rw [haar, ite_eq_right ho.ne']
    push_cast [Nat.cast_sub hn]
    rw [← he]
    norm_num [UniformFrontier.haar, UniformFrontier.bathRows, UniformFrontier.allRows,
      cbCurveBath, physicalRows]
  have hw := (UniformFrontier.charges_decrease (by decide : 2 ≤ 6) le_rfl hp ho (le_refl c)).1
  have h₀ := UniformFrontier.haar_nonneg (by decide : 2 ≤ 6) hp ho c
  refine cbCurve_fine_integral (m := false) ho (by simp) id (cbCurveRead U)
    (w := (UniformFrontier.haar 6 p o c : ℝ)) (by exact_mod_cast h₀)
    ((show (_ : ℝ) ≤ (UniformFrontier.haar 6 2 o c : ℝ) by exact_mod_cast hw).trans_eq h₂)
    ?_ hr hr (cbCurve_full_price hk' hU hu hS hs hD hd)
  intro g
  rw [cbCurve_fine ho (by omega) hS.isHermitian hD]
  norm_num [UniformFrontier.haar, UniformFrontier.bathRows, UniformFrontier.allRows]

theorem cbCurve_measured {p : ℕ} (hp : 2 ≤ p) (s : Fin p) (ho : 0 < o) (hx : ¬ (o = 1 ∧ c = 0))
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let μ := law (Fin p × (Fin (cbCurveBath true c * 6 ^ o) × I))
    let f := fun g ↦ cbCurveFine (cbCurveBath true c) o S D (closedRowBlock s g) /
      closedTracedProbe Uᵀ g
    Integrable f μ ∧
      (∫ g, f g ∂μ) ≤ (checkerboardCurvature true o c : ℝ) * ‖D‖ ^ 2 := by
  obtain ⟨hk, he⟩ := cbCurve_row_size true ho c
  have hn : rows false o c ≤ p * (cbCurveBath true c * 6 ^ o) := by
    simp only [he, rows, physicalRows, Bool.false_eq_true, ite_false, ite_true, one_mul]
    gcongr
  have hw : 0 ≤ (haar true o c : ℝ) := by
    unfold haar
    rw [ite_eq_right ho.ne']
    positivity
  exact cbCurve_fine_integral (m := true) ho (fun h ↦ hx h.2) (closedRowBlock s)
    (closedTracedProbe Uᵀ) hw le_rfl (fun g ↦ cbCurve_fine_haar true ho hS.isHermitian hD _)
    he.symm.le hn (cbCurve_block_price s hk hU hu hS hs hD hd)

end PEPSProofs.ReadoutBorn

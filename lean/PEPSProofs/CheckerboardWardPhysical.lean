import PEPSProofs.CheckerboardWardWhiteMoments
import QICLean.Algebra.TensorPowerPartialTrace
import QICLean.Analysis.TraceDistance

/-! The density probe swaps the virtual coordinates and leaves the
physical coordinates unchanged. Its value is the purity after the
physical partial trace. -/

open Matrix TensorPower PermutationRepresentation Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : Type*} [Fintype L] [DecidableEq L]

open HigherWard

variable {p : ℕ}

def cbWardRegisters (L : Type*) (p : ℕ) : (L → White p) ≃ (L → Fin 6) × (L → Fin p) :=
  Equiv.arrowProdEquivProdArrow L (fun _ ↦ Fin 6) (fun _ ↦ Fin p)

abbrev cbWardPhysical (L : Type*) := cbWardRegisters L 2

def cbWardReduced (S : Op L p) :=
  Matrix.partialTraceRight (S.submatrix (cbWardRegisters L p).symm (cbWardRegisters L p).symm)

omit [Fintype L] [DecidableEq L] in
theorem cbWard_physical_action {k : ℕ} (τ : Equiv.Perm (Fin k))
    (x y : Fin k → L → White p) :
    let e := copiesProductEquiv (cbWardRegisters L p) k
    (∀ l, cbWardLegPerm τ (fun v ↦ x v l) = (fun v ↦ y v l)) ↔
      copyPerm (L → Fin 6) k τ (e x).1 = (e y).1 ∧ (e y).2 = (e x).2 := by
  intro e
  constructor
  · intro h
    have hp l v := congrArg Prod.fst (congrFun (h l) v)
    have hq l v := congrArg Prod.snd (congrFun (h l).symm v)
    exact ⟨funext fun v ↦ funext fun l ↦ hp l v,
      funext fun v ↦ funext fun l ↦ hq l v⟩
  · rintro ⟨hp, hq⟩ l
    funext v
    exact Prod.ext (congrFun (congrFun hp v) l) (congrFun (congrFun hq.symm v) l)

theorem cbWard_site_density {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    let e := copiesProductEquiv (cbWardRegisters L p) k
    cbWardSiteOp (fun _ : L ↦ cbWardLegOperator (Fin 6) (Fin p) τ) =
      (permOp (copyPerm (L → Fin 6) k) τ ⊗ₖ
        (1 : Matrix (Fin k → L → Fin p) (Fin k → L → Fin p) ℂ)).submatrix e e := by
  intro e
  ext y x
  simp only [cbWard_site_apply,
    cbWard_leg_apply, Fintype.prod_boole, cbWard_physical_action, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, permOp_apply_apply, Matrix.one_apply, ite_and,
    ite_mul, one_mul, zero_mul]
  rfl

theorem cbWard_pull_trace {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (A * B.submatrix e e).trace = (A.submatrix e.symm e.symm * B).trace := by
  rw [← Matrix.trace_submatrix_equiv e.symm (A * B.submatrix e e),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

theorem cbWard_eval_density {k : ℕ} (τ : Equiv.Perm (Fin k)) (A : Fin k → Op L p) :
    cbWardEval A (fun _ ↦ cbWardLegOperator (Fin 6) (Fin p) τ) =
      (finKronecker (fun i ↦ cbWardReduced (A i)) * permOp (copyPerm (L → Fin 6) k) τ).trace := by
  rw [cbWardEval, cbWard_site_density, cbWard_pull_trace, ← Matrix.trace_partialTraceRight_mul,
    Matrix.rectKronecker_eq_finKronecker, Matrix.partialTraceRight_finKronecker_reindex]
  rfl

theorem cbWard_swap_trace {D : Type*} [Fintype D] [DecidableEq D] (B : Matrix D D ℂ) :
    (rectKronecker (fun _ : Fin 2 ↦ B) * permOp (copyPerm D 2) cbWardPair).trace =
      (B * B).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, permOp_apply_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← (finTwoArrowEquiv D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [rectKronecker_apply, Fin.prod_univ_two]
  rfl

theorem cbWard_spin_hermitian (U : Rotations L p) {S : Op L p} (h : S.IsHermitian) :
    (cbWardSpin U S).IsHermitian := by
  let K := rectKronecker fun l ↦ (U l : Matrix (White p) (White p) ℂ)
  have he : cbWardSpin U S = Kᴴ * S * K := by
    unfold K
    rw [cbWardSpin, Matrix.rectKronecker_conjTranspose]
    rfl
  rw [he]
  change (Kᴴ * S * K)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

theorem cbWard_density_eq {S : Op L p} (h : S.IsHermitian) :
    cbWardEval (cbWardDouble S) (fun _ ↦ densityProbe p) = ((‖cbWardReduced S‖ ^ 2 : ℝ) : ℂ) := by
  rw [densityProbe, cbWard_eval_density]
  have hr : (cbWardReduced S).IsHermitian := Matrix.partialTraceRight_isHermitian (h.submatrix _)
  change (rectKronecker (fun _ : Fin 2 ↦ cbWardReduced S) * _).trace = _
  rw [cbWard_swap_trace]
  rw [Matrix.frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← hr.apply j i, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem cbWard_rawH_eq {S : CbWardWhiteOp L} (h : S.IsHermitian) :
    cbWardRawH S = ((‖cbWardReduced S‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [cbWardRawH, cbWardDensityProbe, cbWardWhiteProbe, zero_smul, sub_zero,
    densityProbe] using cbWard_density_eq h

end PEPSProofs.ReadoutBorn

import PEPSProofs.BiasConstantHadamard
import PEPSProofs.BiasConstantBackground
import TNLean.PEPS.TorusMatchedProjectorExpansion

/-! Pointwise change of basis in `bias:eq:meanbackground`.
TNLean moves the virtual matrices through the labelled torus bonds. -/

open TNLean.PEPS QICLean.ComplexGaussian
noncomputable section

namespace PEPSProofs.BiasConstant

theorem hadamard_symm (a b : Fin 2) : hadamard a b = hadamard b a := by
  simp only [hadamard, Matrix.of_apply, Nat.mul_comm a.val b.val]

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext a b : 1
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [hadamard_symm a _, hadamard_orthogonal]

theorem hadamard_dress (A : TorusLegs (Fin 2) → ℂ) (b : TorusLegs (Fin 2)) :
    torusLegDress hadamard hadamard hadamard hadamard A b = ∑ i, hadamardLegs b i * A i := by
  unfold torusLegDress Matrix.vecMul dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change A i * torusLegGaugeMatrix hadamard hadamard hadamard hadamard i b = _
  rw [torusLegGaugeMatrix_apply, hadamardLegs_apply, hadamard_symm i.1 b.1,
    hadamard_symm i.2.2.2 b.2.2.2]
  ring

variable {L : ℕ} [NeZero L]

theorem virtual_rotation (A : NativeTorusRows L 2 2) :
    nativeTorusSquaredNorm (fun v s b ↦ ∑ i, hadamardLegs b i * A v s i) =
    nativeTorusSquaredNorm A := by
  unfold nativeTorusSquaredNorm
  refine Finset.sum_congr rfl fun s _ ↦ congrArg Complex.normSq ?_
  let H := fun _ : TorusVertex L L ↦ hadamard
  have h := torusBondNetwork_legGauge (fun v ↦ A v (s v)) 1 1 H H H H
  simp only [H, Pi.one_apply, mul_one, hadamard_mul_self] at h
  simp_rw [← hadamard_dress]
  exact h.symm

theorem physical_trace (u v : Fin 2 → ℂ) :
    (∑ a, (∑ s, hadamard a s * u s) * star (∑ t, hadamard a t * v t)) =
      ∑ s, u s * star (v s) := by
  simp only [star_sum, star_mul, hadamard_real, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [show ∀ a t, hadamard a s * u s * (star (v t) * hadamard a t) =
      hadamard a s * hadamard a t * (u s * star (v t)) by intros; ring,
    ← Finset.sum_mul, hadamard_orthogonal]
  simp

theorem physical_rotation (A : NativeTorusRows L 2 2) :
    nativeTorusSquaredNorm (fun v a i ↦ ∑ s, hadamard a s * A v s i) =
      nativeTorusSquaredNorm A := by
  apply Complex.ofReal_injective
  rw [nativeTorusSquaredNorm_eq_gram, nativeTorusSquaredNorm_eq_gram]
  congr 1
  funext v q
  unfold nativeTorusGram
  simp_rw [physical_trace]

def rotateRows (A : NativeTorusRows L 2 2) : NativeTorusRows L 2 2 :=
  fun v a b ↦ ∑ s, ∑ i, hadamard a s * hadamardLegs b i * A v s i

theorem rotateRows_norm (A : NativeTorusRows L 2 2) :
    nativeTorusSquaredNorm (rotateRows A) = nativeTorusSquaredNorm A := by
  unfold rotateRows
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [physical_rotation, virtual_rotation]

theorem divideRows_norm (A : NativeTorusRows L 2 2) (d : TorusVertex L L → ℂ) :
    nativeTorusSquaredNorm (fun v a b ↦ A v a b / d v) =
      nativeTorusSquaredNorm A / ∏ v, ‖d v‖ ^ 2 := by
  unfold nativeTorusSquaredNorm
  simp_rw [torusBondNetwork_one, Finset.prod_div_distrib, ← Finset.sum_div,
    Complex.normSq_div, map_prod, Complex.normSq_eq_norm_sq, ← Finset.sum_div]

def backgroundScale (μ : ℂ) (U : Finset (TorusVertex L L)) (v : TorusVertex L L) : ℂ :=
  (Real.sqrt 32 : ℂ) * if v ∈ U then μ else 1

theorem backgroundScale_prod (μ : ℂ) (U : Finset (TorusVertex L L)) :
    (∏ v, ‖backgroundScale μ U v‖ ^ 2) = 32 ^ (L * L) * (‖μ‖ ^ 2) ^ U.card := by
  have hf : Finset.univ.filter (fun v ↦ v ∈ U) = U := by ext; simp
  simp only [backgroundScale, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32), apply_ite norm, norm_one, ite_pow, one_pow,
    Finset.prod_mul_distrib, ← Finset.prod_filter, hf, Finset.prod_const, Finset.card_univ]
  simp [TorusVertex]

def pinnedRows (r : ℂ) (x : nativeTorusSamples L 2 2) (U : Finset (TorusVertex L L)) :
    NativeTorusRows L 2 2 :=
  fun v a b ↦ (if v ∈ U then r else 0) * coordinate (a, b) (x v) +
    if (a, b) = 0 then 1 else 0

def pinnedNorm (r : ℂ) (x : nativeTorusSamples L 2 2) (U : Finset (TorusVertex L L)) : ℝ :=
  nativeTorusSquaredNorm (pinnedRows r x U)

omit [NeZero L] in
theorem rotate_fill {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (U : Finset (TorusVertex L L)) :
    (fun v a b ↦ rotateRows (fill (sampleRows μ σ x) U) v a b / backgroundScale μ U v) =
      pinnedRows ((σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ)) (fun v ↦ hadamardSample (x v)) U := by
  funext v a b
  have hp : (a, b) = 0 ↔ a = 0 ∧ b = 0 := Prod.mk.injEq _ _ _ _ |>.to_iff
  by_cases hv : v ∈ U
  · simp only [rotateRows, fill, sampleRows, nativeTorusGaussianRows, backgroundScale,
      hv, ↓reduceIte, hadamard_normalized hμ, pinnedRows, hp]
    exact add_comm _ _
  · have hn : (Real.sqrt 32 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 32 ≠ 0)
    simp only [rotateRows, fill, backgroundScale, pinnedRows, hp, hv, ↓reduceIte, mul_one,
      zero_mul, zero_add, hadamard_sum_one]
    split <;> simp [hn]

/-- The normalized native family equals the pinned product background
simultaneously for every active set, before taking any expectation. -/
theorem meanBackground_eq_pinned {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ)
    (x : nativeTorusSamples L 2 2) :
    meanBackground μ σ x =
      pinnedNorm ((σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ)) (fun v ↦ hadamardSample (x v)) := by
  funext U
  rw [meanBackground, normalized, pinnedNorm, ← rotate_fill hμ, divideRows_norm,
    rotateRows_norm, backgroundScale_prod, div_div]

end PEPSProofs.BiasConstant

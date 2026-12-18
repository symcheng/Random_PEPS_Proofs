import PEPSProofs.BiasConstantBackground
import PEPSProofs.BiasConstantProjection

/-! The deterministic part of `bias:eq:pairedprojection` on the native
torus. Both physical rows have the same mean in the original basis. -/

open QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Keeping the unused physical label at the updated site counts every
configuration twice after summing over the new physical label. -/
private theorem sum_physical_update {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (f : (V → Fin 2) → ℝ) :
    (∑ s : Fin 2, ∑ τ, f (Function.update τ v s)) = 2 * ∑ τ, f τ := by
  let swap : Fin 2 × (V → Fin 2) → Fin 2 × (V → Fin 2) :=
    fun p ↦ (p.2 v, Function.update p.2 v p.1)
  have hinv : Function.Involutive swap := by
    rintro ⟨s, τ⟩
    simp [swap, Function.update_idem]
  have h := Fintype.sum_equiv hinv.toPerm (fun p ↦ f (Function.update p.2 v p.1))
    (fun p ↦ f p.2) (fun _ ↦ rfl)
  simpa [Fintype.sum_prod_type] using h

variable {L : ℕ} [NeZero L]

/-- Group the labelled bond assignments by their four legs at the site.
No independence of the four labels is needed, even for a self-bond. -/
private theorem native_environment (v : TorusVertex L L)
    (R : TorusVertex L L → TorusLegs (Fin 2) → ℂ) :
    ∃ a : TorusLegs (Fin 2) → ℂ, ∀ S : TorusVertex L L → TorusLegs (Fin 2) → ℂ,
      (∀ w, w ≠ v → S w = R w) → torusBondNetwork S 1 1 = ∑ j, a j * S v j := by
  let B := (TorusVertex L L → Fin 2) × (TorusVertex L L → Fin 2)
  let legs (b : B) (w : TorusVertex L L) : TorusLegs (Fin 2) :=
    (b.2 w, b.1 w, b.2 (w.1, w.2 - 1), b.1 (w.1 - 1, w.2))
  let weight (b : B) := ∏ w ∈ Finset.univ.erase v, R w (legs b w)
  refine ⟨fun j ↦ ∑ b : B with legs b v = j, weight b, fun S hS ↦ ?_⟩
  rw [torusBondNetwork_one, ← Fintype.sum_prod_type']
  change (∑ b : B, ∏ w, S w (legs b w)) = _
  rw [← Finset.sum_fiberwise Finset.univ (fun b : B ↦ legs b v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), (Finset.mem_filter.mp hb).2]
  congr 1
  exact Finset.prod_congr rfl fun w hw ↦ congrFun (hS w (Finset.mem_erase.mp hw).1) _

private def amplitude (R : NativeTorusRows L 2 2) (τ : TorusVertex L L → Fin 2) : ℂ :=
  torusBondNetwork (fun w ↦ R w (τ w)) 1 1

/-- The same environment acts on either physical row and is fixed before
the new sample is chosen. The inactive entry is one, so the mean is the
old amplitude multiplied by μ. -/
private theorem amplitude_insert (μ : ℂ) (σ : ℝ) (A : Finset (TorusVertex L L))
    (v : TorusVertex L L) (hv : v ∉ A) (x : nativeTorusSamples L 2 2)
    (τ : TorusVertex L L → Fin 2) :
    ∃ a : TorusLegs (Fin 2) → ℂ, ∀ s : Fin 2, ∀ y : Sample (Fin 2 × TorusLegs (Fin 2)),
      amplitude (fill (sampleRows μ σ (Function.update x v y)) (insert v A))
          (Function.update τ v s) =
        μ * amplitude (fill (sampleRows μ σ x) A) τ + ∑ j, a j * coordinate (s, j) y := by
  let R := fun w ↦ fill (sampleRows μ σ x) A w (τ w)
  obtain ⟨a, ha⟩ := native_environment v R
  refine ⟨fun j ↦ a j * σ, fun s y ↦ ?_⟩
  let S := fun w ↦ fill (sampleRows μ σ (Function.update x v y)) (insert v A) w
    (Function.update τ v s w)
  have hS (w) (hw : w ≠ v) : S w = R w := by
    funext j
    simp [R, S, fill, sampleRows, nativeTorusGaussianRows, hw]
  change torusBondNetwork S 1 1 = μ * torusBondNetwork R 1 1 + _
  rw [ha S hS, ha R (fun _ _ ↦ rfl), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [R, S, fill, sampleRows, nativeTorusGaussianRows, hv]
  ring

private theorem meanBackground_mul {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ)
    (x : nativeTorusSamples L 2 2) (U : Finset (TorusVertex L L)) :
    meanBackground μ σ x U * (32 ^ (L * L) * (‖μ‖ ^ 2) ^ U.card) =
      nativeTorusSquaredNorm (fill (sampleRows μ σ x) U) := by
  rw [meanBackground, normalized, div_div, div_mul_cancel₀ _ (by positivity)]

/-- Original-basis form of `bias:eq:pairedprojection`, before reciprocation.
The coefficients are fixed independently of the replacement at the site.
The two projections become the mean and centered rows by
`paired_projection_split`. -/
theorem native_projection {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ) (A : Finset (TorusVertex L L))
    (v : TorusVertex L L) (hv : v ∉ A) (x : nativeTorusSamples L 2 2)
    (hx : 0 < meanBackground μ σ x A) :
    ∃ c : TorusLegs (Fin 2) → ℂ, ∀ y : Sample (Fin 2 × TorusLegs (Fin 2)),
      meanBackground μ σ x A * (∑ s : Fin 2,
        Complex.normSq (1 + ∑ j, c j * coordinate (s, j) y)) ≤
        2 * meanBackground μ σ (Function.update x v y) (insert v A) := by
  let m := fun τ ↦ μ * amplitude (fill (sampleRows μ σ x) A) τ
  let C := 32 ^ (L * L) * (‖μ‖ ^ 2) ^ (insert v A).card
  have hC : 0 < C := by unfold C; positivity
  have hm : meanNormSq m = meanBackground μ σ x A * C := by
    simp only [meanNormSq, m, Complex.normSq_mul, ← Finset.mul_sum]
    rw [Complex.normSq_eq_norm_sq, mul_comm]
    unfold C
    rw [Finset.card_insert_of_notMem hv, pow_succ _ A.card,
      ← mul_assoc (32 ^ (L * L) : ℝ), ← mul_assoc, meanBackground_mul hμ]
    rfl
  choose a ha using amplitude_insert μ σ A v hv x
  refine ⟨projectedCoeff m a, fun y ↦ ?_⟩
  have h := paired_projection m (fun s τ ↦ ∑ j, a τ j * coordinate (s, j) y)
    (hm.symm ▸ mul_pos hx hC)
  have hz (s : Fin 2) := projectedRow_sum m a (fun j ↦ coordinate (s, j) y)
  simp_rw [hz, m, ← ha] at h
  apply (mul_le_mul_iff_left₀ hC).mp
  rw [mul_right_comm, ← hm, mul_assoc 2, show
    meanBackground μ σ (Function.update x v y) (insert v A) * C = _ from
      meanBackground_mul hμ σ (Function.update x v y) (insert v A)]
  exact h.trans_eq (sum_physical_update v (fun τ ↦ Complex.normSq
    (amplitude (fill (sampleRows μ σ (Function.update x v y)) (insert v A)) τ)))

end PEPSProofs.BiasConstant

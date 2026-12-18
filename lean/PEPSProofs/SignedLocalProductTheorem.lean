import PEPSProofs.SignedLocalProductDefectCount
import PEPSProofs.SignedLocalProductExact
import PEPSProofs.SignedLocalProductOperator
import PEPSProofs.SignedLocalProductPerturbation
import PEPSProofs.SignedLocalProductRectangleReduction

/-! `thm:signedlocalproducts` on the original Gaussian torus at p = D = 2.
The reference Gram and the error bound refer to the same unswept matrix. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory Filter Asymptotics
open scoped Matrix Topology ENNReal

/-- Pass from the Euclidean operator estimate to the input-vector test. -/
theorem tubeMatrixBound_of_norm {P B : Type} [Fintype P] [Fintype B] [DecidableEq B]
    {t : ℕ} (ht : 1 ≤ t) (V W : Matrix P B ℂ) (x y : Bool)
    (href : ∀ u : B → ℂ, (∑ p, ‖(W *ᵥ u) p‖ ^ 2) =
      (if x = y then (17 / 16 : ℝ) else 1 / 2) * ∑ b, ‖u b‖ ^ 2)
    (hd : ‖V.toEuclideanLin.toContinuousLinearMap - W.toEuclideanLin.toContinuousLinearMap‖ ≤
      (1 / (10 * (t : ℝ))) / 8) : TubeMatrixBound V x y t := by
  let z := if x = y then (17 / 16 : ℝ) else 1 / 2
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 / (10 * (t : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 10 * (t : ℝ))]
    linarith
  have hw (u : EuclideanSpace ℂ B) :
      ‖W.toEuclideanLin.toContinuousLinearMap u‖ ^ 2 = z * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact href (fun i ↦ u i)
  intro u
  have h := gram_sandwich_of_opNorm_sub_le _ _ (by positivity) hu
    (show 1 / 2 ≤ z by unfold z; split <;> norm_num) hw hd (WithLp.toLp 2 u)
  simp only [EuclideanSpace.norm_sq_eq] at h
  exact h

/-- Uniform Gram control for the same radius as the Gaussian event. -/
theorem rectangle_bound (r t : ℕ) (ht : 1 ≤ t) :
    RectangleBound r t (tubeRadius (1 / 100000) r t) := by
  intro A x y hA
  exact tubeMatrixBound_of_norm ht _ _ x y (reference_norm_sq r x y)
    (rectangle_operator_bound ht A x y hA (row_defect_count x y) (col_defect_count x y))

/-- `thm:signedlocalproducts`. For L = n+1, N = L², both the strict
success probability limit and the mean relative error bound hold under
the original p = D = 2 Gaussian law. The value of the estimator at the
one-site torus is immaterial to either asymptotic assertion. -/
theorem signed_local_products (K r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hr : (fun n ↦ (r n : ℝ)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ) / Real.log (Real.log ((n+1)^2 : ℕ))))
    (hsmall : (fun n ↦ (K n : ℝ) ^ 2 * ((r n : ℝ) + 1)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ))) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0)) ∧
      1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (signedLocalRelativeError n (A n) ω)
        ∂nativeTorusLaw (n+1) 2 2) atTop := by
  let A' (n : ℕ) : nativeTorusSamples (n+1) 2 2 → ℂ := if n = 0 then 0 else A n
  have he (n : ℕ) (hn : 1 ≤ n) : A' n = A n := ite_eq_right (by omega)
  have hm : Measurable (A' 0) := by
    simp only [A', ↓reduceIte]
    exact measurable_const
  have hl : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A' n) := by
    intro n h
    rw [he n (by have := h.out; omega)]
    exact hlocal n
  obtain ⟨hprob, hmean⟩ := native_conclusions_of_rectangle K r A' hm hl hK hr hsmall
    (d := 1 / 100000) (by norm_num) (by norm_num) rectangle_bound
  constructor
  · intro ε hε hε₁
    refine (hprob ε hε hε₁).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [he n hn]
  · refine hmean.trans_eq (liminf_congr ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [he n hn]

end PEPSProofs.SignedLocalProduct

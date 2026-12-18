import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Pairing the tube Gram bounds with the common exterior in
`app:separatortubes`. We keep the exterior amplitudes, allowing arbitrary
correlations across the boundary legs of different tubes. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped Matrix
noncomputable section

variable {B P : Type*} [Fintype B] {t : ℕ}

/-- Apply all the tube maps to a joint boundary vector. -/
def tubeOutput (V : Fin t → Matrix P B ℂ) (x : (Fin t → B) → ℂ) (p : Fin t → P) : ℂ :=
  ∑ b, x b * ∏ i, V i (p i) (b i)

private theorem tubeOutput_cons (V : Fin (t + 1) → Matrix P B ℂ)
    (x : (Fin (t + 1) → B) → ℂ) (p : P) (q : Fin t → P) :
    tubeOutput V x (Fin.cons p q) =
      (V 0 *ᵥ fun b ↦ tubeOutput (fun i ↦ V i.succ) (fun c ↦ x (Fin.cons b c)) q) p := by
  unfold tubeOutput
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ B)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Matrix.mulVec, dotProduct, mul_sum, mul_left_comm]

private theorem sum_gram_bounds {I : Type*} [Fintype I] {l r : ℝ} (x y : I → ℝ)
    (h : ∀ i, l * x i ≤ y i ∧ y i ≤ r * x i) :
    l * ∑ i, x i ≤ ∑ i, y i ∧ ∑ i, y i ≤ r * ∑ i, x i := by
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun i _ ↦ (h i).1, sum_le_sum fun i _ ↦ (h i).2⟩

variable [Fintype P]

/-- Tensoring two-sided Gram estimates. The lower and upper multipliers
may vary independently across tubes. -/
theorem tubeOutput_bounds (V : Fin t → Matrix P B ℂ) (l r : Fin t → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hV : ∀ (i : Fin t) (u : B → ℂ),
      l i * (∑ b, ‖u b‖ ^ 2) ≤ (∑ p, ‖(V i *ᵥ u) p‖ ^ 2) ∧
      (∑ p, ‖(V i *ᵥ u) p‖ ^ 2) ≤ r i * ∑ b, ‖u b‖ ^ 2)
    (x : (Fin t → B) → ℂ) :
    (∏ i, l i) * (∑ b, ‖x b‖ ^ 2) ≤ (∑ p, ‖tubeOutput V x p‖ ^ 2) ∧
    (∑ p, ‖tubeOutput V x p‖ ^ 2) ≤ (∏ i, r i) * ∑ b, ‖x b‖ ^ 2 := by
  induction t with
  | zero => simp [tubeOutput]
  | succ t ih =>
    let y (b : B) (c : Fin t → B) := x (Fin.cons b c)
    let W (i : Fin t) := V i.succ
    let u (q : Fin t → P) (b : B) := tubeOutput W (y b) q
    have htail := sum_gram_bounds (fun b ↦ ∑ c, ‖y b c‖ ^ 2)
      (fun b ↦ ∑ q, ‖tubeOutput W (y b) q‖ ^ 2)
      (fun b ↦ ih W (fun i ↦ l i.succ) (fun i ↦ r i.succ)
        (fun i ↦ hl i.succ) (fun i ↦ hr i.succ) (fun i ↦ hV i.succ) (y b))
    have hhead := sum_gram_bounds (fun q ↦ ∑ b, ‖u q b‖ ^ 2)
      (fun q ↦ ∑ p, ‖(V 0 *ᵥ u q) p‖ ^ 2) (fun q ↦ hV 0 (u q))
    rw [sum_comm (f := fun q b ↦ ‖u q b‖ ^ 2)] at hhead
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc, mul_assoc,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ B)).sum_comp,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ P)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, tubeOutput_cons]
    rw [sum_comm (f := fun p q ↦ ‖(V 0 *ᵥ u q) p‖ ^ 2)]
    exact ⟨(mul_le_mul_of_nonneg_left htail.1 (hl 0)).trans hhead.1,
      hhead.2.trans (mul_le_mul_of_nonneg_left htail.2 (hr 0))⟩

variable {K : Type*} [Fintype K]

/-- The external factor depends only on the fixed exterior amplitudes.
The index `k` runs over the exterior physical configurations. -/
def exteriorWeight (E : K → (Fin t → B) → ℂ) : ℝ :=
  ∑ k, ∑ b, ‖E k b‖ ^ 2

/-- Full squared norm after inserting the selected tubes. -/
def tubeExteriorNormSq (V : Fin t → Matrix P B ℂ) (E : K → (Fin t → B) → ℂ) : ℝ :=
  ∑ k, ∑ p, ‖tubeOutput V (E k) p‖ ^ 2

/-- The same exterior weight works for every choice of the tube maps
and their reference scalars satisfying the single-tube Gram bounds. -/
theorem tubeExteriorNormSq_bounds (V : Fin t → Matrix P B ℂ) (z : Fin t → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : ∀ i, 0 ≤ z i)
    (hV : ∀ (i : Fin t) (u : B → ℂ),
      (1 - η) * z i * (∑ b, ‖u b‖ ^ 2) ≤ (∑ p, ‖(V i *ᵥ u) p‖ ^ 2) ∧
      (∑ p, ‖(V i *ᵥ u) p‖ ^ 2) ≤ (1 + η) * z i * ∑ b, ‖u b‖ ^ 2)
    (E : K → (Fin t → B) → ℂ) :
    (1 - η) ^ t * (∏ i, z i) * exteriorWeight E ≤ tubeExteriorNormSq V E ∧
    tubeExteriorNormSq V E ≤ (1 + η) ^ t * (∏ i, z i) * exteriorWeight E := by
  have h := sum_gram_bounds (fun k ↦ ∑ b, ‖E k b‖ ^ 2)
    (fun k ↦ ∑ p, ‖tubeOutput V (E k) p‖ ^ 2)
    (fun k ↦ tubeOutput_bounds V (fun i ↦ (1 - η) * z i) (fun i ↦ (1 + η) * z i)
      (fun i ↦ mul_nonneg (sub_nonneg.mpr hη₁) (hz i))
      (fun i ↦ mul_nonneg (add_nonneg zero_le_one hη) (hz i)) hV (E k))
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    tubeExteriorNormSq, exteriorWeight] using h

/-- Positivity of the full norm for even one choice of tube maps suffices
to make the common exterior factor positive. -/
theorem exteriorWeight_pos_of_tubeExteriorNormSq_pos (V : Fin t → Matrix P B ℂ)
    (E : K → (Fin t → B) → ℂ) (hZ : 0 < tubeExteriorNormSq V E) :
    0 < exteriorWeight E := by
  by_contra! hE
  have hzero (k : K) (b : Fin t → B) : E k b = 0 := by
    have h : ‖E k b‖ ^ 2 ≤ 0 := calc
      _ ≤ ∑ c, ‖E k c‖ ^ 2 := single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ b)
      _ ≤ exteriorWeight E :=
        single_le_sum (f := fun j ↦ ∑ c, ‖E j c‖ ^ 2)
          (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)) (mem_univ k)
      _ ≤ 0 := hE
    simpa using h.antisymm (sq_nonneg _)
  simp [tubeExteriorNormSq, tubeOutput, hzero] at hZ

end

end PEPSProofs.SignedLocalProduct

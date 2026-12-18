import PEPSProofs.CheckerboardDimerWick

/-! The insertion at an unscaled Wishart entry acts on its matrix powers
by opening a product at each occurrence of the covariance matrix. -/

open MeasureTheory QICLean.ComplexGaussian Finset Matrix
open scoped Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {D b : ℕ}

def wickCoeff (b : ℕ) (i j : Fin D) : Matrix (Fin b × Fin D) (Fin b × Fin D) ℂ :=
  (1 : Matrix (Fin b) (Fin b) ℂ) ⊗ₖ single i j (1 : ℂ)

def wickGram (x : Sample (Fin b × Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  fun i j ↦ cbCurveForm (wickCoeff b i j) x

theorem wickGram_eq (hb : 0 < b) (x : Sample (Fin b × Fin D)) :
    wickGram x = (b : ℂ) • gaussianProbeMatrix x := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, gaussianProbeMatrix_apply, gaussianSiteEntry,
    mul_inv_cancel_left₀ (by exact_mod_cast hb.ne' : (b : ℂ) ≠ 0)]
  simp [wickGram, wickCoeff, cbCurveForm, deletionRawQuadratic, Fintype.sum_prod_type,
    Matrix.single, Matrix.one_apply, ite_and]

theorem wickCoeff_trace (b : ℕ) (i j : Fin D) :
    (wickCoeff b i j).trace = if i = j then (b : ℂ) else 0 := by
  rw [wickCoeff, trace_kronecker, trace_one, Fintype.card_fin]
  by_cases h : i = j
  · subst j
    simp
  · rw [trace_single_eq_of_ne i j _ h, mul_zero, ite_eq_right h]

theorem wickGram_diff (b : ℕ) (i j u v : Fin D) :
    WickDiff (wickCoeff b i j) (fun x ↦ wickGram x u v)
      (fun x ↦ wickGram x u j * (1 : Matrix (Fin D) (Fin D) ℂ) i v) := by
  have h := WickDiff.form (wickCoeff b i j) (wickCoeff b u v)
  have he : cbCurveForm (wickCoeff b u v * wickCoeff b i j) =
      (fun x ↦ wickGram x u j * (1 : Matrix (Fin D) (Fin D) ℂ) i v) := by
    funext x
    unfold wickCoeff
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    by_cases hvi : v = i
    · subst v
      simp [wickGram, wickCoeff]
    · simp [hvi, Ne.symm hvi, Matrix.one_apply, cbCurveForm, deletionRawQuadratic]
  rw [he] at h
  exact h

def wickPowerVariation (i j : Fin D) (k : ℕ) (W : Matrix (Fin D) (Fin D) ℂ) (u v : Fin D) :=
  ∑ t ∈ range k, (W ^ (t + 1)) u j * (W ^ (k - 1 - t)) i v

theorem wickPowerVariation_succ (i j : Fin D) (k : ℕ) (W : Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D) :
    wickPowerVariation i j (k + 1) W u v =
      ∑ a, (wickPowerVariation i j k W u a * W a v +
        (W ^ k) u a * (W a j * (1 : Matrix (Fin D) (Fin D) ℂ) i v)) := by
  rw [sum_add_distrib, wickPowerVariation, sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  congr 1
  · simp only [wickPowerVariation, Finset.sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← mul_sum, ← Matrix.mul_apply, ← pow_succ,
      show k - 1 - t + 1 = k - t by have := mem_range.mp ht; omega]
  · simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, ← pow_succ]

theorem wickGram_pow_diff (b : ℕ) (i j : Fin D) (k : ℕ) (u v : Fin D) :
    WickDiff (wickCoeff b i j) (fun x ↦ (wickGram x ^ k) u v)
      (fun x ↦ wickPowerVariation i j k (wickGram x) u v) := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, wickPowerVariation, range_zero, sum_empty]
    exact WickDiff.const _
  | succ k ih =>
    simp_rw [wickPowerVariation_succ, pow_succ (wickGram _) k, Matrix.mul_apply]
    exact WickDiff.sum univ fun a _ ↦ (ih a).mul (wickGram_diff b i j a v)

theorem wickPowerVariation_trace (i j : Fin D) (k : ℕ) (W : Matrix (Fin D) (Fin D) ℂ) :
    ∑ u, wickPowerVariation i j k W u u = (k : ℂ) * (W ^ k) i j := by
  unfold wickPowerVariation
  rw [sum_comm]
  have h (t : ℕ) (ht : t ∈ range k) :
      ∑ u, (W ^ (t + 1)) u j * (W ^ (k - 1 - t)) i u = (W ^ k) i j := by
    simp_rw [mul_comm ((W ^ (t + 1)) _ j)]
    rw [← Matrix.mul_apply, ← pow_add, show k - 1 - t + (t + 1) = k by
      have := mem_range.mp ht
      omega]
  rw [sum_congr rfl h]
  simp

theorem wickGram_trace_diff (b : ℕ) (i j : Fin D) (k : ℕ) :
    WickDiff (wickCoeff b i j) (fun x ↦ (wickGram x ^ k).trace)
      (fun x ↦ (k : ℂ) * (wickGram x ^ k) i j) := by
  simp_rw [← wickPowerVariation_trace i j k]
  exact WickDiff.sum univ fun a _ ↦ wickGram_pow_diff b i j k a a

/-- Mixed traces before averaging. In particular a zero-length trace is D. -/
def wickTraces (W : Matrix (Fin D) (Fin D) ℂ) (rs : List ℕ) : ℂ :=
  (rs.map fun k ↦ (W ^ k).trace).prod

def wickTracesVariation (i j : Fin D) (W : Matrix (Fin D) (Fin D) ℂ) : List ℕ → ℂ
  | [] => 0
  | r :: rs => (r : ℂ) * (W ^ r) i j * wickTraces W rs +
      (W ^ r).trace * wickTracesVariation i j W rs

theorem wickTraces_diff (b : ℕ) (i j : Fin D) (rs : List ℕ) :
    WickDiff (wickCoeff b i j) (fun x ↦ wickTraces (wickGram x) rs)
      (fun x ↦ wickTracesVariation i j (wickGram x) rs) := by
  induction rs with
  | nil =>
    simp only [wickTracesVariation, wickTraces, List.map_nil, List.prod_nil]
    exact WickDiff.const 1
  | cons r rs ih =>
    simp only [wickTracesVariation, wickTraces, List.map_cons, List.prod_cons]
    exact (wickGram_trace_diff b i j r).mul ih

theorem wickTraces_integrable (b D : ℕ) (rs : List ℕ) :
    Integrable (fun x : Sample (Fin b × Fin D) ↦ wickTraces (wickGram x) rs)
      (law (Fin b × Fin D)) := by
  by_cases h : 0 < D
  · exact (wickTraces_diff b ⟨0,h⟩ ⟨0,h⟩ rs).integrable.1
  · have : D = 0 := by omega
    subst D
    cases rs <;> simp [wickTraces, Matrix.trace]

theorem wick_close (W : Matrix (Fin D) (Fin D) ℂ) (k r : ℕ) :
    ∑ i, ∑ j, (W ^ k) j i * (W ^ r) i j = (W ^ (k + r)).trace := by
  rw [sum_comm, pow_add]
  rfl

theorem wick_split (W : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    ∑ i, ∑ j, wickPowerVariation i j k W j i =
      ∑ t ∈ range k, (W ^ (t + 1)).trace * (W ^ (k - 1 - t)).trace := by
  simp only [wickPowerVariation]
  simp_rw [sum_comm (s := (univ : Finset (Fin D))) (t := range k)]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rfl

/-- Record each marked position separately, including repeated orders.
The first component counts the choices inside that trace. -/
def wickJoins (k : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | r :: rs => (r, (k + r) :: rs) :: (wickJoins k rs).map (fun p ↦ (p.1, r :: p.2))

theorem wick_join (W : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (rs : List ℕ) :
    ∑ i, ∑ j, (W ^ k) j i * wickTracesVariation i j W rs =
      ((wickJoins k rs).map (fun p ↦ (p.1 : ℂ) * wickTraces W p.2)).sum := by
  induction rs with
  | nil => simp [wickJoins, wickTracesVariation]
  | cons r rs ih =>
    have h (i j : Fin D) :
        (W ^ k) j i * wickTracesVariation i j W (r :: rs) =
        (r : ℂ) * ((W ^ k) j i * (W ^ r) i j) * wickTraces W rs +
        (W ^ r).trace * ((W ^ k) j i * wickTracesVariation i j W rs) := by
      rw [wickTracesVariation]
      ring
    simp only [h, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, wick_close, ih,
      wickJoins, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [← List.sum_map_mul_left]
    congr 1
    · simp [wickTraces, mul_assoc]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      simp only [wickTraces, List.map_cons, List.prod_cons]
      ring

end PEPSProofs.ReadoutBorn

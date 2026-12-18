import PEPSProofs.CheckerboardDimerWickPower

/-! Split a cycle at a second occurrence or join it to another marked
cycle. The resulting unscaled Wishart moments have one lower degree. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {D b : ℕ}

def wickMoment (D b : ℕ) (rs : List ℕ) : ℂ :=
  ∫ x : Sample (Fin b × Fin D), wickTraces (wickGram x) rs ∂law (Fin b × Fin D)

def wickJacobian (W : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (rs : List ℕ) (i j : Fin D) :=
  wickPowerVariation i j k W j i * wickTraces W rs + (W ^ k) j i * wickTracesVariation i j W rs

theorem wick_marked_diff (b : ℕ) (i j : Fin D) (k : ℕ) (rs : List ℕ) :
    WickDiff (wickCoeff b i j)
      (fun x ↦ (wickGram x ^ k) j i * wickTraces (wickGram x) rs)
      (fun x ↦ wickJacobian (wickGram x) k rs i j) := by
  exact (wickGram_pow_diff b i j k j i).mul (wickTraces_diff b i j rs)

private theorem wick_inserted (D b k : ℕ) (rs : List ℕ) :
    wickMoment D b ((k + 1) :: rs) =
      ∑ i : Fin D, ∑ j : Fin D, ∫ x : Sample (Fin b × Fin D),
        cbCurveForm (wickCoeff b i j) x * ((wickGram x ^ k) j i * wickTraces (wickGram x) rs)
        ∂law (Fin b × Fin D) := by
  have hi (i j : Fin D) (_ : j ∈ univ) := (wick_marked_diff b i j k rs).integrable.2.2
  simp_rw [← integral_finsetSum _ (hi _)]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (hi i))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [wickTraces, List.map_cons, List.prod_cons, pow_succ', Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rfl

private theorem wick_diagonal (D b k : ℕ) (rs : List ℕ) :
    ∑ i : Fin D, ∑ j : Fin D, (wickCoeff b i j).trace *
      (∫ x : Sample (Fin b × Fin D), (wickGram x ^ k) j i * wickTraces (wickGram x) rs
        ∂law (Fin b × Fin D)) = (b : ℂ) * wickMoment D b (k :: rs) := by
  simp only [wickCoeff_trace, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  rw [← integral_finsetSum _ (fun i _ ↦ (wick_marked_diff b i i k rs).integrable.1)]
  simp only [← Finset.sum_mul]
  rfl

theorem wickJacobian_sum (W : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (rs : List ℕ) :
    ∑ i, ∑ j, wickJacobian W (k + 1) rs i j =
      (D : ℂ) * wickTraces W ((k + 1) :: rs) +
      (∑ t ∈ range k, wickTraces W ((t + 1) :: (k - t) :: rs)) +
      ((wickJoins (k + 1) rs).map fun p ↦ (p.1 : ℂ) * wickTraces W p.2).sum := by
  simp only [wickJacobian, sum_add_distrib, ← Finset.sum_mul, wick_split, wick_join]
  rw [sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, trace_one, Fintype.card_fin,
    wickTraces, List.map_cons, List.prod_cons, add_mul, Finset.sum_mul, mul_assoc]
  ring

private theorem wick_list_integral (D b : ℕ) (ps : List (ℕ × List ℕ)) :
    let F (x : Sample (Fin b × Fin D)) :=
      (ps.map fun p ↦ (p.1 : ℂ) * wickTraces (wickGram x) p.2).sum
    Integrable F (law (Fin b × Fin D)) ∧ (∫ x, F x ∂law (Fin b × Fin D)) =
      (ps.map fun p ↦ (p.1 : ℂ) * wickMoment D b p.2).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := (wickTraces_integrable b D p.2).const_mul (p.1 : ℂ)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨h.add ih.1, ?_⟩
    rw [integral_add h ih.1, ih.2, integral_const_mul]
    rfl

private theorem wick_variation_integral (D b k : ℕ) (rs : List ℕ) :
    ∑ i : Fin D, ∑ j : Fin D, ∫ x : Sample (Fin b × Fin D),
      wickJacobian (wickGram x) (k + 1) rs i j ∂law (Fin b × Fin D) =
      (D : ℂ) * wickMoment D b ((k + 1) :: rs) +
      (∑ t ∈ range k, wickMoment D b ((t + 1) :: (k - t) :: rs)) +
      ((wickJoins (k + 1) rs).map fun p ↦ (p.1 : ℂ) * wickMoment D b p.2).sum := by
  have hi (i j : Fin D) (_ : j ∈ univ) := (wick_marked_diff b i j (k + 1) rs).integrable.2.1
  have hd := (wickTraces_integrable b D ((k + 1) :: rs)).const_mul (D : ℂ)
  have hs (t : ℕ) (_ : t ∈ range k) := wickTraces_integrable b D ((t + 1) :: (k - t) :: rs)
  have hj := wick_list_integral D b (wickJoins (k + 1) rs)
  simp_rw [← integral_finsetSum _ (hi _)]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (hi i))]
  simp_rw [wickJacobian_sum]
  have hds : Integrable (fun x : Sample (Fin b × Fin D) ↦
      (D : ℂ) * wickTraces (wickGram x) ((k + 1) :: rs) +
      ∑ t ∈ range k, wickTraces (wickGram x) ((t + 1) :: (k - t) :: rs))
      (law (Fin b × Fin D)) := hd.add (integrable_finsetSum _ hs)
  rw [integral_add hds hj.1, hj.2,
    integral_add hd (integrable_finsetSum _ hs), integral_finsetSum _ hs, integral_const_mul]
  rfl

/-- The unscaled complex Wishart recurrence. A selected trace of length
k+2 is shortened, split, or joined to one marked remaining trace. -/
theorem wickMoment_step (D b k : ℕ) (rs : List ℕ) :
    wickMoment D b ((k + 2) :: rs) =
      ((b : ℂ) + D) * wickMoment D b ((k + 1) :: rs) +
      (∑ t ∈ range k, wickMoment D b ((t + 1) :: (k - t) :: rs)) +
      ((wickJoins (k + 1) rs).map fun p ↦ (p.1 : ℂ) * wickMoment D b p.2).sum := by
  have hi (i j : Fin D) := (wick_marked_diff b i j (k + 1) rs).integral
  rw [wick_inserted]
  simp_rw [hi, sum_add_distrib]
  rw [wick_diagonal, wick_variation_integral]
  ring

end PEPSProofs.ReadoutBorn

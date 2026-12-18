import PEPSProofs.BiasConstantDoubleNetwork

/-! The two-hole product expansion in the proof of `bias:eq:markedidentity`,
before the cancellation of disconnected marked components. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (P : Ports G) (r : ℂ) (x : V → Sample ReplicaIndex)

/-- Both holes carry the antisymmetric factor. Ordinary sites use noise only on `U`. -/
def signedWeight (U : Finset V) (v w : V) (a : DoubleConfig V) : ℂ :=
  ∏ u, doubleGram P {v,w} (if u ∈ insert v (insert w U) then r else 0) a u (x u)

private theorem split_holes (v w : V) (hvw : v ≠ w) (g f : V → ℂ)
    (h : ∀ u, u ≠ v → u ≠ w → f u = g u) :
    (∏ u, f u) = f v * (f w * ∏ u ∈ (Finset.univ.erase v).erase w, g u) := by
  have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.mul_prod_erase _ _ hw]
  congr 2
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  obtain ⟨huw, hu⟩ := Finset.mem_erase.mp hu
  exact h u (Finset.mem_erase.mp hu).1 huw

private def copyProduct (A : Finset V) (a : SingleConfig V) : ℂ :=
  ∏ u, copyGram P (if u ∈ A then r else 0) a u (x u)

private theorem signedWeight_expand (U : Finset V) (v w : V) (hvw : v ≠ w)
    (hv : v ∉ U) (hw : w ∉ U) (a : DoubleConfig V) :
    signedWeight P r x U v w a =
      copyProduct P r x (insert v (insert w U)) a.1 * copyProduct P r x U a.2 -
      copyProduct P r x (insert v U) a.1 * copyProduct P r x (insert w U) a.2 -
      copyProduct P r x (insert w U) a.1 * copyProduct P r x (insert v U) a.2 +
      copyProduct P r x U a.1 * copyProduct P r x (insert v (insert w U)) a.2 := by
  let g := fun u ↦ copyGram P (if u ∈ U then r else 0) a.1 u (x u) *
    copyGram P (if u ∈ U then r else 0) a.2 u (x u)
  simp only [signedWeight, copyProduct, ← Finset.prod_mul_distrib]
  rw [split_holes v w hvw g _, split_holes v w hvw g _, split_holes v w hvw g _,
    split_holes v w hvw g _, split_holes v w hvw g _]
  · simp [doubleGram, hv, hw, hvw, hvw.symm]
    ring
  all_goals intro u huv huw; simp [g, doubleGram, huv, huw]

variable (s : Finset (SingleConfig V)) (F : Finset V → ℝ)

/-- The two orientations of each hole assignment contribute equally after summation.
The one-copy contraction formula is the only input about `F`. -/
theorem gap_eq_signed
    (hF : ∀ U : Finset V, (F U : ℂ) =
      ∑ a ∈ s, ∏ u, copyGram P (if u ∈ U then r else 0) a u (x u))
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    2 * (gap F U v w : ℂ) = ∑ a ∈ s ×ˢ s, signedWeight P r x U v w a := by
  change ∀ A, (F A : ℂ) = ∑ a ∈ s, copyProduct P r x A a at hF
  simp only [signedWeight_expand P r x U v w hvw hv hw, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
    ← hF, gap, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

end PEPSProofs.BiasConstant

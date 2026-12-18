import PEPSProofs.GraphSupport

/-! The original-basis estimator in the proof of `bias:thm:constant`.
The inactive tensor has every entry equal to one. Its normalized Gram
allows independent ket and bra labels even across the support boundary. -/

open ManyBody (Edge)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- The partial contraction on the all-ones background, normalized to one
on the empty support for positive bond dimension. -/
def productF (A : SiteRows G D p) (U : Finset V) : ℝ :=
  (doubleContraction (fun v ↦ if v ∈ U then activeGram A v else
    Matrix.of (fun _ _ ↦ (1 : ℂ)))).re / (D : ℝ) ^ (2 * Fintype.card (Edge G))

private abbrev OutsideEdge (G : SimpleGraph V) (U : Finset V) :=
  {e : Edge G // ¬edgeTouches U e}

private def supportWeight (A : SiteRows G D p) (U : Finset V)
    (x : TouchEdge G U → Fin D × Fin D) : ℂ :=
  ∏ v : U, activeGram A v.1 (atSupport v (fun e ↦ (x e).1)) (atSupport v (fun e ↦ (x e).2))

private theorem weight_restrict (A : SiteRows G D p) (U : Finset V)
    (x : Edge G → Fin D × Fin D) :
    (∏ v : V, (if v ∈ U then activeGram A v else Matrix.of (fun _ _ ↦ (1 : ℂ)))
      (atSite v (fun e ↦ (x e).1)) (atSite v (fun e ↦ (x e).2))) =
      supportWeight A U (fun e ↦ x e.1) := by
  let f (v : V) := (if v ∈ U then activeGram A v else Matrix.of (fun _ _ ↦ (1 : ℂ)))
    (atSite v (fun e ↦ (x e).1)) (atSite v (fun e ↦ (x e).2))
  calc
    _ = ∏ v ∈ U, f v :=
      (Finset.prod_subset U.subset_univ (fun v _ hv ↦ by simp [f, hv])).symm
    _ = ∏ v : U, f v.1 := (Finset.prod_coe_sort (f := f) U).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      simp only [f, v.2, ite_true]
      rfl

/-- Each edge disjoint from the active sites gives a free pair of labels. -/
private theorem doubleContraction_eq_sum (A : SiteRows G D p) (U : Finset V) :
    doubleContraction (fun v ↦ if v ∈ U then activeGram A v else Matrix.of (fun _ _ ↦ (1 : ℂ))) =
      (D : ℂ) ^ (2 * Fintype.card (OutsideEdge G U)) *
        ∑ x : TouchEdge G U → Fin D × Fin D, supportWeight A U x := by
  let split := Equiv.piEquivPiSubtypeProd (edgeTouches (G := G) U) (fun _ ↦ Fin D × Fin D)
  let pair := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ Fin D) (fun _ ↦ Fin D)
  calc
    _ = ∑ z : (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D),
        supportWeight A U z.1 := by
      unfold doubleContraction
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (pair.symm.trans split)
      intro z
      exact weight_restrict A U (pair.symm z)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, pow_mul, sq]

private theorem productF_eq_support (A : SiteRows G D p) (U : Finset V) (hD : D ≠ 0) :
    productF A U = (∑ x : TouchEdge G U → Fin D × Fin D, supportWeight A U x).re /
      (D : ℝ) ^ (2 * Fintype.card (TouchEdge G U)) := by
  have hcard : Fintype.card (Edge G) =
      Fintype.card (OutsideEdge G U) + Fintype.card (TouchEdge G U) := by
    rw [Fintype.card_subtype_compl]
    exact (Nat.sub_add_cancel (Fintype.card_subtype_le (edgeTouches U))).symm
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [productF, doubleContraction_eq_sum, hcard, Nat.mul_add, pow_add,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hD')

variable {W : Type*} [Fintype W] [LinearOrder W] {H : SimpleGraph W} [DecidableRel H.Adj]
variable {U : Finset V} {S : Finset W}

/-- Copying the active rows and their incident legs preserves the normalized
all-ones-background contraction, regardless of the graph outside the support. -/
theorem productF_transport (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) (hD : D ≠ 0) :
    productF A U = productF (iso.transportRows A) S := by
  rw [productF_eq_support A U hD, productF_eq_support (iso.transportRows A) S hD,
    Fintype.card_congr iso.edge]
  congr 2
  apply Fintype.sum_equiv (Equiv.arrowCongr iso.edge (Equiv.refl (Fin D × Fin D)))
  intro x
  let y (e : TouchEdge H S) := x (iso.edge.symm e)
  change supportWeight A U x = supportWeight (iso.transportRows A) S y
  unfold supportWeight
  apply Fintype.prod_equiv iso.site
  intro v
  have hat (proj : Fin D × Fin D → Fin D) :
      atSupport (iso.site v) (fun e ↦ proj (y e)) =
        atSupport v (fun e ↦ proj (x e)) ∘ (iso.incident v).symm := by
    funext e
    have h := iso.incident_comm v ((iso.incident v).symm e)
    rw [Equiv.apply_symm_apply] at h
    simp only [atSupport, y, Function.comp_apply, ← h, Equiv.symm_apply_apply]
  rw [hat Prod.fst, hat Prod.snd]
  simp only [activeGram, Matrix.of_apply, iso.transportRows_apply]

end PEPSProofs.BiasConstant

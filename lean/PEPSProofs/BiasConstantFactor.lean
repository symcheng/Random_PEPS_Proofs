import PEPSProofs.BiasConstantTransport

/-! A factorization used in the connected-support argument for
`bias:eq:markedidentity`. The all-ones background leaves both labels
on each edge free. Exchanging the labels on the edges touching one
region separates the two factors without changing the sum. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

private abbrev Labels (G : SimpleGraph V) (D : ℕ) := Edge G → Fin D × Fin D

private def siteWeight (A : SiteRows G D p) (x : Labels G D) (v : V) : ℂ :=
  activeGram A v (atSite v (fun e ↦ (x e).1)) (atSite v (fun e ↦ (x e).2))

private def weightSum (A : SiteRows G D p) (U : Finset V) : ℂ :=
  ∑ x : Labels G D, ∏ v ∈ U, siteWeight A x v

private theorem productF_eq_weightSum (A : SiteRows G D p) (U : Finset V) :
    productF A U = (weightSum A U).re / (D : ℝ) ^ (2 * Fintype.card (Edge G)) := by
  unfold productF doubleContraction weightSum
  congr 2
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ Fin D)
    (fun _ ↦ Fin D)).symm
  intro x
  rw [← Finset.prod_subset U.subset_univ (f := fun v ↦
    (if v ∈ U then activeGram A v else Matrix.of (fun _ _ ↦ (1 : ℂ)))
      (atSite v x.1) (atSite v x.2)) (fun v _ hv ↦ by simp [hv])]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [ite_eq_left hv]
  rfl

/-- Swapping ket and bra conjugates every active Gram entry. -/
private theorem weightSum_im (A : SiteRows G D p) (U : Finset V) :
    (weightSum A U).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [weightSum, map_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Edge G))
    (Equiv.prodComm (Fin D) (Fin D)))
  intro x
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [siteWeight, activeGram, Matrix.of_apply, map_mul, map_inv₀, map_natCast,
    map_sum, starRingEnd_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
private def exchangeLabels (T : Finset V) (z : Labels G D × Labels G D) :
    Labels G D × Labels G D :=
  (fun e ↦ if edgeTouches T e then z.2 e else z.1 e,
   fun e ↦ if edgeTouches T e then z.1 e else z.2 e)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem exchangeLabels_involutive (T : Finset V) :
    Function.Involutive (exchangeLabels (G := G) (D := D) T) := by
  intro z
  apply Prod.ext <;> funext e <;> by_cases h : edgeTouches T e <;> simp [exchangeLabels, h]

omit [Fintype V] in
private theorem siteWeight_congr (A : SiteRows G D p) (x y : Labels G D) (v : V)
    (h : ∀ e : IncidentEdge G v, x e.val = y e.val) :
    siteWeight A x v = siteWeight A y v := by
  unfold siteWeight
  congr 1 <;> funext e <;> simp only [atSite, h e]

/-- The unused copy of the edge labels contributes one full normalization. -/
private theorem weightSum_factor (A : SiteRows G D p) (S T : Finset V)
    (hdis : Disjoint S T) (hsep : ∀ v ∈ S, ∀ w ∈ T, ¬G.Adj v w) :
    weightSum A (S ∪ T) * (D : ℂ) ^ (2 * Fintype.card (Edge G)) =
      weightSum A S * weightSum A T := by
  have hout (v : V) (hv : v ∈ S) (e : IncidentEdge G v) : ¬edgeTouches T e.val := by
    intro h
    have ha := e.val.property.2
    rcases e.property with he | he <;> rcases h with hw | hw
    · exact Finset.disjoint_left.mp hdis (he.symm ▸ hv) hw
    · exact hsep v hv _ hw (by simpa only [he] using ha)
    · exact hsep v hv _ hw (by simpa only [he] using ha.symm)
    · exact Finset.disjoint_left.mp hdis (he.symm ▸ hv) hw
  calc
    _ = ∑ x : Labels G D, ∑ _y : Labels G D, ∏ v ∈ S ∪ T, siteWeight A x v := by
      rw [weightSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm]
      simp only [Labels, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, pow_mul, sq]
    _ = _ := by
      rw [weightSum, weightSum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv ((exchangeLabels_involutive T).toPerm _)
      intro z
      rw [Finset.prod_union hdis]
      congr 1
      · refine Finset.prod_congr rfl fun v hv ↦ siteWeight_congr A _ _ v fun e ↦ ?_
        exact (ite_eq_right (hout v hv e)).symm
      · refine Finset.prod_congr rfl fun v hv ↦ siteWeight_congr A _ _ v fun e ↦ ?_
        exact (ite_eq_left (incidentToTouch (G := G) ⟨v, hv⟩ e).property).symm

/-- The normalized all-ones-background estimator factors across disjoint
active sets with no edge between them. -/
theorem productF_union_separated (A : SiteRows G D p) (hD : D ≠ 0)
    (S T : Finset V) (hdis : Disjoint S T) (hsep : ∀ v ∈ S, ∀ w ∈ T, ¬G.Adj v w) :
    productF A (S ∪ T) = productF A S * productF A T := by
  have h := congrArg Complex.re (weightSum_factor A S T hdis hsep)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_mul_ofReal,
    Complex.mul_re, weightSum_im, zero_mul, sub_zero] at h
  rw [productF_eq_weightSum, productF_eq_weightSum, productF_eq_weightSum,
    div_mul_div_comm, ← h, mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD))]

end PEPSProofs.BiasConstant

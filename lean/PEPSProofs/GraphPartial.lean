import PEPSProofs.GraphInsertion
import PEPSProofs.TensorBridge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The identity-background partial contraction from the manuscript's model
section. The representation by squared coefficients proves nonnegativity. -/

open ManyBody (Edge)
open scoped Matrix BigOperators ComplexConjugate ComplexOrder

namespace PEPSProofs

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- Each vertex supplies `p` physical rows with the specified virtual indices. -/
abbrev SiteRows (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) :=
  (v : V) → Fin p → SiteIndex G D v → ℂ

noncomputable def activeGram (A : SiteRows G D p) (v : V) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  Matrix.of fun i j ↦ (p : ℂ)⁻¹ * ∑ s : Fin p, A v s i * conj (A v s j)

/-- Active sites carry the normalized Gram and inactive sites carry the identity. -/
noncomputable def activityOperators (A : SiteRows G D p) (U : Finset V) : SiteOperators G D :=
  fun v ↦ if v ∈ U then activeGram A v else 1

/-- The normalized partial contraction `F(U)`. -/
noncomputable def partialContraction (A : SiteRows G D p) (U : Finset V) : ℝ :=
  (doubleContraction (activityOperators A U)).re / (D : ℝ) ^ Fintype.card (Edge G)

/-- Operators corresponding to inserting a previously inactive site. -/
theorem activityOperators_insert (A : SiteRows G D p) (U : Finset V) (v : V) :
    activityOperators A (insert v U) = Function.update (activityOperators A U) v (activeGram A v) := by
  funext w
  by_cases h : w = v
  · subst w
    simp [activityOperators]
  · rw [Function.update_of_ne h]
    simp [activityOperators, h]

theorem activityOperators_update_one (A : SiteRows G D p) (U : Finset V) (v : V) (hv : v ∉ U) :
    Function.update (activityOperators A U) v 1 = activityOperators A U := by
  funext w
  by_cases h : w = v
  · subst w
    simp [activityOperators, hv]
  · exact Function.update_of_ne h _ _

/-- Rescaling the active amplitudes by `1 / √p` and adding an orthonormal
virtual output alphabet at inactive sites gives the two Gram factors. -/
noncomputable def partialAmplitude (A : SiteRows G D p) (U : Finset V) (v : V)
    (s : Fin p ⊕ SiteIndex G D v) (i : SiteIndex G D v) : ℂ :=
  if v ∈ U then
    match s with
    | .inl phys => (↑(Real.sqrt p) : ℂ)⁻¹ * A v phys i
    | .inr _ => 0
  else
    match s with
    | .inl _ => 0
    | .inr virtual => if i = virtual then 1 else 0

theorem partialAmplitude_gram (A : SiteRows G D p) (U : Finset V) (v : V)
    (i j : SiteIndex G D v) :
    (∑ s : Fin p ⊕ SiteIndex G D v, partialAmplitude A U v s i * conj (partialAmplitude A U v s j)) =
      activityOperators A U v i j := by
  classical
  rw [Fintype.sum_sum_type]
  by_cases hv : v ∈ U
  · simp only [activityOperators, partialAmplitude, hv, ite_true, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero, activeGram, Matrix.of_apply, map_mul, map_inv₀,
      Complex.conj_ofReal]
    have hscale : ((↑(Real.sqrt p) : ℂ)⁻¹) ^ 2 = (p : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← hscale]
    ring
  · simp only [activityOperators, partialAmplitude, hv, ite_false, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp
      · simp [h, Ne.symm h]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp

/-- Normalized partial contractions are nonnegative for every input tensor. -/
theorem partialContraction_nonneg (A : SiteRows G D p) (U : Finset V) :
    0 ≤ partialContraction A U := by
  classical
  have h := finite_double_layer_summation (K := Edge G → Fin D)
    (fun v ↦ (Finset.univ : Finset (Fin p ⊕ SiteIndex G D v)))
    (fun v s η ↦ partialAmplitude A U v s (atSite v η))
  have expand : _ = doubleContraction (activityOperators A U) := h.trans (by
    unfold doubleContraction
    refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
    apply Finset.prod_congr rfl
    intro v _
    exact partialAmplitude_gram A U v (atSite v ket) (atSite v bra))
  have hsum : 0 ≤ (doubleContraction (activityOperators A U)).re := by
    rw [← expand, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun σ _ ↦ Complex.normSq_nonneg _)
  unfold partialContraction
  exact div_nonneg hsum (by positivity)

/-- The one-hole environment is the Gram matrix of the surrounding amplitudes
after pinning the virtual labels incident to the hole. Inactive sites use the
separate virtual output alphabet of `partialAmplitude`. -/
theorem activity_cavityKernel_posSemidef [NeZero p] (A : SiteRows G D p) (U : Finset V)
    (v : V) : (cavityKernel (activityOperators A U) v).PosSemidef := by
  classical
  let P (w : V) := Fin p ⊕ SiteIndex G D w
  let rows (w : V) : Finset (P w) := if w = v then {Sum.inl 0} else Finset.univ
  let pin (j : SiteIndex G D v) (w : V) (s : P w) (ket : Edge G → Fin D) : ℂ :=
    if w = v then (if atSite v ket = j then 1 else 0)
    else partialAmplitude A U w s (atSite w ket)
  let B : Matrix ↥(Fintype.piFinset rows) (SiteIndex G D v) ℂ :=
    Matrix.of fun σ j ↦ ∑ ket : Edge G → Fin D, ∏ w, pin j w (σ.1 w) ket
  have hB : cavityKernel (activityOperators A U) v = Bᴴ * B := by
    ext i j
    have hpair := finite_double_layer_pairing rows (pin j) (pin i)
    calc
      _ = ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D,
          ∏ w, ∑ s ∈ rows w, pin j w s ket * star (pin i w s bra) := by
        unfold cavityKernel
        refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
        have hrest :
            (∏ w ∈ Finset.univ.erase v, ∑ s ∈ rows w, pin j w s ket * star (pin i w s bra)) =
              ∏ w ∈ Finset.univ.erase v, activityOperators A U w (atSite w ket) (atSite w bra) := by
          apply Finset.prod_congr rfl
          intro w hw
          have hwv := Finset.ne_of_mem_erase hw
          simpa only [rows, pin, hwv, ite_false, Complex.star_def] using
            partialAmplitude_gram A U w (atSite w ket) (atSite w bra)
        rw [hrest]
        by_cases hbra : atSite v bra = i <;> by_cases hket : atSite v ket = j <;>
          simp [rows, pin, hbra, hket]
      _ = _ := by
        rw [← hpair]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply,
          Finset.univ_eq_attach]
        rw [Finset.sum_attach (Fintype.piFinset rows)
          (fun σ ↦ star (∑ η : Edge G → Fin D, ∏ w, pin i w (σ w) η) *
            (∑ η : Edge G → Fin D, ∏ w, pin j w (σ w) η))]
        apply Finset.sum_congr rfl
        intro σ _
        exact mul_comm _ _
  exact hB ▸ Matrix.posSemidef_conjTranspose_mul_self B

/-- With every site inactive, bra and ket indices coincide on every edge. -/
theorem doubleContraction_identity :
    doubleContraction (G := G) (D := D) (fun _ ↦ 1) = (D : ℂ) ^ Fintype.card (Edge G) := by
  classical
  unfold doubleContraction
  have inner (ket : Edge G → Fin D) :
      (∑ bra : Edge G → Fin D, ∏ v : V,
        (1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) (atSite v ket) (atSite v bra)) = 1 := by
    rw [Finset.sum_eq_single ket]
    · simp
    · intro bra _ hne
      have hp : ∃ e : Edge G, ket e ≠ bra e := by
        by_contra! h
        exact hne (funext (fun e ↦ (h e).symm))
      obtain ⟨e, hne⟩ := hp
      refine Finset.prod_eq_zero (Finset.mem_univ e.1.1) ?_
      have hil : atSite e.1.1 ket ≠ atSite e.1.1 bra := by
        intro h
        exact hne (congrFun h ⟨e, Or.inl rfl⟩)
      simp [hil]
    · simp
  simp only [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem partialContraction_empty (A : SiteRows G D p) (hD : D ≠ 0) :
    partialContraction A ∅ = 1 := by
  have hi : activityOperators A ∅ = fun _ ↦ 1 := by
    funext v
    simp [activityOperators]
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  unfold partialContraction
  rw [hi, doubleContraction_identity, ← Complex.ofReal_natCast D, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact div_self (pow_ne_zero _ hd)

/-- The normalized cavity is positive semidefinite, including the zero
convention when the trace vanishes on an exceptional input. -/
theorem activity_cavityState_posSemidef [NeZero p] (A : SiteRows G D p) (U : Finset V)
    (v : V) : (cavityState (activityOperators A U) v).PosSemidef := by
  have hK := activity_cavityKernel_posSemidef A U v
  let trace := (cavityKernel (activityOperators A U) v).trace
  have h := Complex.nonneg_iff.mp hK.trace_nonneg
  have hre : (↑trace.re : ℂ) = trace := by
    apply Complex.ext
    · simp
    · exact h.2
  have hinv : 0 ≤ trace⁻¹ := by
    rw [← hre, ← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr h.1, by simp⟩
  exact hK.smul hinv


/-- The same site data in TNLean's PEPS type, with the uniform bond dimension. -/
def siteRowsTensor (A : SiteRows G D p) : TNLean.PEPS.Tensor G p where
  bondDim _ := D
  component v η s := A v s η

/-- The unnormalized squared PEPS norm. -/
noncomputable def graphSquaredNorm (A : SiteRows G D p) : ℝ :=
  ∑ σ : V → Fin p, Complex.normSq (TNLean.PEPS.stateCoeff (siteRowsTensor A) σ)

theorem graphSquaredNorm_eq_partialContraction (A : SiteRows G D p) (hp : p ≠ 0) (hD : D ≠ 0) :
    graphSquaredNorm A = (p : ℝ) ^ Fintype.card V * (D : ℝ) ^ Fintype.card (Edge G) *
      partialContraction A Finset.univ := by
  classical
  let y : (∅ : Finset V) → Fin p := fun v ↦ (Finset.notMem_empty v.1 v.2).elim
  have h := bornWeight_eq_normalizedDoubleLayer (siteRowsTensor A) hp ∅ y
  have hgram : ∀ (ket bra : Edge G → Fin D) (v : V),
      outcomeEntry (siteRowsTensor A) ∅ y v ket bra / (if v ∈ (∅ : Finset V) then 1 else (p : ℂ)) =
        activityOperators A Finset.univ v (atSite v ket) (atSite v bra) := by
    intro ket bra v
    simp [activityOperators, activeGram, outcomeEntry, outcomeRows, siteRowsTensor,
      div_eq_mul_inv, mul_comm]
  have hbody :
      (∑ ket : TNLean.PEPS.VirtualConfig (siteRowsTensor A),
        ∑ bra : TNLean.PEPS.VirtualConfig (siteRowsTensor A),
          ∏ v : V, outcomeEntry (siteRowsTensor A) ∅ y v ket bra /
            (if v ∈ (∅ : Finset V) then 1 else (p : ℂ))) =
      doubleContraction (activityOperators A Finset.univ) := by
    unfold doubleContraction
    refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
    exact Finset.prod_congr rfl fun v _ ↦ hgram ket bra v
  have hborn : bornWeight (siteRowsTensor A) ∅ y = graphSquaredNorm A := by
    have hrows : outcomeRows ∅ y = fun _ : V ↦ Finset.univ := by
      funext v
      simp [outcomeRows]
    simp [bornWeight, graphSquaredNorm, hrows]
  rw [hborn, Finset.card_empty, Nat.sub_zero, hbody] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast p, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre, partialContraction]
  have hn : (D : ℝ) ^ Fintype.card (Edge G) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD)
  field_simp


/-- The unnormalized one-hole trace is the identity-background contraction. -/
theorem activity_cavityKernel_trace (A : SiteRows G D p) (U : Finset V) (v : V) (hv : v ∉ U) :
    (cavityKernel (activityOperators A U) v).trace = doubleContraction (activityOperators A U) := by
  calc
    _ = doubleContraction (Function.update (activityOperators A U) v 1) := by
      rw [doubleContraction_update_eq_trace, Matrix.mul_one]
    _ = _ := by rw [activityOperators_update_one A U v hv]

theorem activity_cavityState_trace_one (A : SiteRows G D p) (U : Finset V) (v : V)
    (hv : v ∉ U) (hF : partialContraction A U ≠ 0) :
    (cavityState (activityOperators A U) v).trace = 1 := by
  apply cavityState_trace
  rw [activity_cavityKernel_trace A U v hv]
  intro h
  exact hF (by simp [partialContraction, h])

/-- The real insertion ratio in the manuscript is the operator readout of
the normalized one-hole cavity. -/
theorem activity_readout_eq_cavityTrace [NeZero p] (A : SiteRows G D p) (U : Finset V) (v : V)
    (hv : v ∉ U) (hD : D ≠ 0) :
    partialContraction A (insert v U) / partialContraction A U =
      (cavityState (activityOperators A U) v * activeGram A v).trace.re := by
  have hbase := (activity_cavityKernel_posSemidef A U v).trace_nonneg
  rw [activity_cavityKernel_trace A U v hv] at hbase
  set base := doubleContraction (activityOperators A U)
  set new := doubleContraction (activityOperators A (insert v U))
  have hbaseReal : base = (base.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using (Complex.nonneg_iff.mp hbase).2.symm
  have hnorm : (D : ℝ) ^ Fintype.card (Edge G) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD)
  calc
    _ = new.re / base.re := by
      unfold partialContraction
      exact div_div_div_cancel_right₀ hnorm _ _
    _ = (new / base).re := by
      rw [hbaseReal]
      simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    _ = _ := by
      dsimp only [base, new]
      rw [activityOperators_insert]
      have h := congrArg Complex.re (insertion_ratio_eq_trace (activityOperators A U) v (activeGram A v))
      simpa only [activityOperators_update_one A U v hv] using h

end PEPSProofs

import PEPSProofs.AmplitudeFinitePowersCorrection
import PEPSProofs.AmplitudeFinitePowersLog

/-! The symbolic hard-core polynomial and the corrected finite contraction
in the proof of `amp:thm:finitepowers`. Weight is an explicit input. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

/-- Keep the degree marker until evaluation at one. -/
def markedTaylor (j n : ℕ) (x : ℝ) : Polynomial ℝ :=
  (trunc (j + 1) (exp ℝ)).comp (-Polynomial.monomial n x)

theorem markedTaylor_one (j n : ℕ) (x : ℝ) :
    (markedTaylor j n x).eval 1 = expTrunc j (-x) := by
  rw [markedTaylor, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_monomial,
    one_pow, mul_one, Polynomial.eval, eval₂_trunc_eq_sum_range, expTrunc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RingHom.id_apply, coeff_exp]
  simp [div_eq_mul_inv, mul_comm]

private theorem markedTaylor_series (j n : ℕ) (x : ℝ) (hn : 0 < n) :
    (markedTaylor j n x : ℝ⟦X⟧) = taylorFactor j (monomial n x) := by
  have hs : HasSubst (-(monomial n x : ℝ⟦X⟧)) :=
    HasSubst.of_constantCoeff_zero' (by
      rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
        ite_eq_right hn.ne, neg_zero])
  have h := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom ℝ)
    (-Polynomial.monomial n x) (trunc (j + 1) (exp ℝ))
  rw [markedTaylor, Polynomial.comp_eq_aeval, taylorFactor, subst_coe hs]
  simpa using h.symm

variable {ι : Type*}

/-- Polynomial correction obtained from the nonzero low-weight log monomials. -/
def markedCorrection (Z : PatchSeries ι) (z : ι → ℝ) (h j : ℕ) : Polynomial ℝ :=
  ∏ a ∈ retainedTerms Z h, markedTaylor j a.1 (logValue Z z a)

theorem markedCorrection_one (Z : PatchSeries ι) (z : ι → ℝ) (h j : ℕ) :
    (markedCorrection Z z h j).eval 1 =
      correctionWeight j (retainedTerms Z h) (logValue Z z) := by
  simp only [markedCorrection, Polynomial.eval_prod, markedTaylor_one, correctionWeight]

theorem markedCorrection_cancels (P : Polynomial (MvPolynomial ι ℚ)) (z : ι → ℝ)
    (hP : P.coeff 0 = 1) {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) :
    Polynomial.X ^ h ∣ P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z) *
      markedCorrection P z h j - 1 := by
  have h0 : constantCoeff (P : PatchSeries ι) = 1 := hP
  have hw : (markedCorrection P z h j : ℝ⟦X⟧) =
      ∏ a ∈ retainedTerms (P : PatchSeries ι) h,
        taylorFactor j (monomial a.1 (logValue P z a)) := by
    change Polynomial.coeToPowerSeries.ringHom (∏ a ∈ retainedTerms (P : PatchSeries ι) h,
      markedTaylor j a.1 (logValue P z a)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro a ha
    have hn := (retained_weight (P : PatchSeries ι) h0 (a := a) (h := h) ha).1
    rw [Polynomial.coeToPowerSeries.ringHom_apply, markedTaylor_series j a.1 _ hn]
  have he := retained_correction_cancels (P : PatchSeries ι) z h0 hh hj
  rw [← hw, specialize, ← Polynomial.polynomial_map_coe, X_pow_dvd_iff] at he
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one]
  exact he i hi

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total weight of all connected components of a vertex support. -/
def familyWeight (w : Finset V → ℕ) (A : Finset V) : ℕ :=
  letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  ∑ C, w (componentPatch G A C)

def familyVariables (A : Finset V) : MvPolynomial (Finset V) ℚ :=
  letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  ∏ C, MvPolynomial.X (componentPatch G A C)

/-- The empty support gives 1. The other supports contain no isolated vertex,
so every component indexes a patch of at least two sites. -/
def hardCore (Λ : Finset V) (w : Finset V → ℕ) : Polynomial (MvPolynomial (Finset V) ℚ) :=
  ∑ A ∈ Λ.powerset with ∀ v ∈ A, ∃ u ∈ A, G.Adj v u,
    Polynomial.monomial (familyWeight G w A) (familyVariables G A)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private theorem componentPatch_nonempty (A : Finset V)
    (C : (G.induce (A : Set V)).ConnectedComponent) : (componentPatch G A C).Nonempty := by
  classical
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    exact ⟨v.val, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩

omit [LinearOrder V] [DecidableRel G.Adj] in
private theorem familyWeight_pos (w : Finset V → ℕ)
    {A : Finset V} (hw : ∀ B ⊆ A, B.Nonempty → 0 < w B) (hne : A.Nonempty) :
    0 < familyWeight G w A := by
  classical
  obtain ⟨v, hv⟩ := hne
  let : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  let C := (G.induce (A : Set V)).connectedComponentMk ⟨v, hv⟩
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨C, Finset.mem_univ _, hw _ (by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact x.property) (componentPatch_nonempty G A C)⟩

theorem hardCore_constant (Λ : Finset V) (w : Finset V → ℕ)
    (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A) : (hardCore G Λ w).coeff 0 = 1 := by
  rw [hardCore, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp [familyWeight, familyVariables]
  · intro A ha hA
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
    have hp := familyWeight_pos G w (A := A) (fun B hB ↦ hw B (hB.trans hs))
      (Finset.nonempty_iff_ne_empty.mpr hA)
    rw [Polynomial.coeff_monomial, ite_eq_right hp.ne']

variable {G} {D p : ℕ}

/-- Evaluation at y = 1 recovers the contraction with the single-site
scales removed, for the original TNLean site rows. -/
theorem hardCore_one (T : SiteRows G D p) (hD : D ≠ 0) (Λ : Finset V)
    (hne : ∀ v ∈ Λ, partialContraction T {v} ≠ 0) (w : Finset V → ℕ) :
    ((hardCore G Λ w).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ)
      (patchCoeff (unitPatchNorm T)))).eval 1 = unitPatchNorm T Λ := by
  rw [unitPatchNorm_eq_sum_components T hD Λ hne, hardCore, Polynomial.map_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, one_pow, mul_one]
  simp only [familyVariables, map_prod, MvPolynomial.eval₂Hom_X']

/-- Finite-domain algebra of the correction. The marked polynomial has no
nonconstant terms below h, and evaluating at one gives the actual contraction
times a strictly positive weight. This is independent of the moment estimates. -/
theorem finite_patch_correction (T : SiteRows G D p) (hD : D ≠ 0) (Λ : Finset V)
    (hne : ∀ v ∈ Λ, partialContraction T {v} ≠ 0) (w : Finset V → ℕ)
    (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A) {h j : ℕ} (hh : 0 < h) (hj : h ≤ j)
    (heven : Even j) :
    let P := hardCore G Λ w
    let z := patchCoeff (unitPatchNorm T)
    let W := markedCorrection P z h j
    let Q := P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z) * W
    Polynomial.X ^ h ∣ Q - 1 ∧ 0 < W.eval 1 ∧
      Q.eval 1 = unitPatchNorm T Λ *
        correctionWeight j (retainedTerms (P : PatchSeries (Finset V)) h) (logValue P z) := by
  dsimp only
  refine ⟨markedCorrection_cancels _ _ (hardCore_constant G Λ w hw) hh hj, ?_, ?_⟩
  · rw [markedCorrection_one]
    exact correctionWeight_pos heven _ _
  · rw [Polynomial.eval_mul, hardCore_one T hD Λ hne w, markedCorrection_one]

end PEPSProofs.AmplitudeFinitePowers

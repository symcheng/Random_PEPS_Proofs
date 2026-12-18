import PEPSProofs.AmplitudeFinitePowersSitePair
import PEPSProofs.AmplitudeFinitePowersCorrection
import PEPSProofs.ReadoutClosedCavity
import PEPSProofs.FrontierCutPositivity

/-! Identify the singleton divisor of unitPatchNorm with the squared Gaussian radius on each site. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

theorem empty_cavity_identity (X : SiteRows G D 1) (v : V) :
    cavityState (activityOperators X ∅) v =
      (Fintype.card (SiteIndex G D v) : ℂ)⁻¹ • (1 : Matrix _ _ ℂ) := by
  let M := activityOperators X ∅
  let a : SiteIndex G D v := fun _ ↦ 0
  let c := cavityState M v a a
  have h : cavityState M v = c • (1 : Matrix _ _ ℂ) := by
    ext i j
    have hS : ∀ e : IncidentEdge G v, e ∈ Finset.univ →
        ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1 := by
      intro e _
      have hn := e.val.property.1.ne
      rcases e.property with hv | hv
      · exact ⟨_, fun h ↦ hn (hv.trans h), TNLean.PEPS.edgeRightIncident e.val, rfl, by simp [M, activityOperators]⟩
      · exact ⟨_, fun h ↦ hn.symm (hv.trans h), TNLean.PEPS.edgeLeftIncident e.val, rfl, by simp [M, activityOperators]⟩
    have hf (k : SiteIndex G D v) : fillClosedLabels Finset.univ a k = a := by
      funext e
      simp [fillClosedLabels]
    rw [cavityState_closed_legs M v Finset.univ hS i j a, hf, hf, Matrix.smul_apply, Matrix.one_apply]
    simp [c, funext_iff]
  have ht : (cavityState M v).trace = 1 :=
    activity_cavityState_trace_one X ∅ v (by simp) (by rw [partialContraction_empty X (NeZero.ne D)]; simp)
  rw [h, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at ht
  exact h.trans (by rw [eq_inv_of_mul_eq_one_left ht])

theorem singleton_contraction (X : SiteRows G D 1) (v : V) :
    partialContraction X {v} = (activeGram X v).trace.re / Fintype.card (SiteIndex G D v) := by
  have h := activity_readout_eq_cavityTrace X ∅ v (by simp) (NeZero.ne D)
  rw [partialContraction_empty _ (NeZero.ne D), div_one, empty_cavity_identity,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h
  exact h.trans (by rw [div_eq_inv_mul])

omit [NeZero D] in
theorem gram_numbering (x : gaussianGraphSamples G D 1) (v : V) :
    let e := Fintype.equivFin (SiteIndex G D v)
    activeGram (gaussianGraphRows x) v = (gaussianProbeMatrix (x v)).submatrix e e := by
  intro e
  ext i j
  rw [Matrix.submatrix_apply, gaussianProbeMatrix_apply]
  rfl

def siteFluctuation (v : V) (x : gaussianGraphSiteSample G D 1 v) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  let e := Fintype.equivFin (SiteIndex G D v)
  (fluctuation x).submatrix e e

theorem singleton_normalizes (x : gaussianGraphSamples G D 1) (v : V) :
    (partialContraction (gaussianGraphRows x) {v} : ℂ)⁻¹ • activeGram (gaussianGraphRows x) v =
      siteFluctuation v (x v) + 1 := by
  rw [singleton_contraction, gram_numbering, Matrix.trace_submatrix_equiv, Complex.ofReal_div,
    Complex.ofReal_natCast, inv_div, div_eq_mul_inv, ← smul_smul]
  unfold siteFluctuation fluctuation normalizedGaussianWishart
  simp only [Fintype.card_fin, Matrix.submatrix_sub, Matrix.submatrix_smul]
  ext i j
  simp [Complex.real_smul]

omit [NeZero D] in
theorem partial_complex (X : SiteRows G D 1) (A : Finset V) :
    (partialContraction X A : ℂ) =
      doubleContraction (activityOperators X A) / (D : ℂ) ^ Fintype.card (Edge G) := by
  let c : FrontierFive.Cut G := ⟨∅, ∅, by simp⟩
  have h := (Complex.nonneg_iff.mp (c.cutGram_posSemidef X A).trace_nonneg).2
  rw [c.cutGram_trace_empty rfl X A] at h
  rw [partialContraction, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    show ((doubleContraction (activityOperators X A)).re : ℂ) =
      doubleContraction (activityOperators X A) from Complex.ext rfl h]

def profile (A : Finset V) (M : SiteOperators G D) : SiteOperators G D :=
  fun v ↦ if v ∈ A then M v else 1

theorem norm_contraction (x : gaussianGraphSamples G D 1) (A : Finset V) :
    (unitPatchNorm (gaussianGraphRows x) A : ℂ) =
      doubleContraction (profile A (fun v ↦ siteFluctuation v (x v) + 1)) /
        (D : ℂ) ^ Fintype.card (Edge G) := by
  let X := gaussianGraphRows x
  let s := fun v ↦ (partialContraction X {v} : ℂ)⁻¹
  have h (v : V) : profile (G := G) A (fun u ↦ siteFluctuation u (x u) + 1) v =
      (if v ∈ A then s v else 1) • activityOperators X A v := by
    by_cases hv : v ∈ A
    · simp only [profile, activityOperators, hv, ite_true, s, X, singleton_normalizes]
    · simp [profile, activityOperators, hv]
  rw [unitPatchNorm, Complex.ofReal_div, Complex.ofReal_prod, partial_complex, div_right_comm,
    div_eq_mul_inv (doubleContraction _), ← Finset.prod_inv_distrib, mul_comm]
  congr 1
  simp only [doubleContraction, h, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.mul_sum, s, X]

omit [NeZero D] in
theorem profile_expansion (M : SiteOperators G D) (A : Finset V) :
    doubleContraction (profile A (fun v ↦ M v + 1)) =
      ∑ B ∈ A.powerset, doubleContraction (profile B M) := by
  unfold doubleContraction
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let f (v : V) := M v (atSite v a) (atSite v b)
  let g (v : V) := (1 : Matrix (SiteIndex G D v) _ ℂ) (atSite v a) (atSite v b)
  have hp (B : Finset V) (q : V → ℂ) :
      (∏ v, if v ∈ B then q v else g v) = (∏ v ∈ B, q v) * ∏ v ∈ Bᶜ, g v := by
    rw [← Finset.prod_mul_prod_compl B]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ ite_eq_left hv
    · exact Finset.prod_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_compl.mp hv)
  have hp' (B : Finset V) (N : SiteOperators G D) (v : V) :
      profile B N v (atSite v a) (atSite v b) =
        if v ∈ B then N v (atSite v a) (atSite v b) else g v := by
    by_cases hv : v ∈ B <;> simp [profile, hv, g]
  simp only [hp', Matrix.add_apply]
  change (∏ v, if v ∈ A then f v + g v else g v) =
    ∑ B ∈ A.powerset, ∏ v, if v ∈ B then f v else g v
  rw [hp, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hb ↦ ?_
  rw [hp, mul_assoc, ← Finset.prod_union (by
    exact Finset.disjoint_left.mpr fun v hv hv' ↦ (Finset.mem_compl.mp hv') (Finset.mem_sdiff.mp hv).1)]
  have hsub := Finset.mem_powerset.mp hb
  have hc : A \ B ∪ Aᶜ = Bᶜ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    exact ⟨fun h ↦ h.elim And.right (fun h' h'' ↦ h' (hsub h'')),
      fun h ↦ or_iff_not_imp_right.mpr fun hh ↦ ⟨not_not.mp hh, h⟩⟩
  rw [hc]

omit [Fintype V] [LinearOrder V] in
theorem complex_coefficient (z : Finset V → ℝ) (F : Finset V → ℂ)
    (hz : ∀ A, (z A : ℂ) = ∑ B ∈ A.powerset, F B) (A : Finset V) :
    (patchCoeff z A : ℂ) = F A := by
  have hre := patchCoeff_eq_of_expansion z (fun B ↦ (F B).re) A (fun B _ ↦ by
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re (hz B))
  have him := patchCoeff_eq_of_expansion (fun _ ↦ 0) (fun B ↦ (F B).im) A (fun B _ ↦ by
    simpa only [Complex.ofReal_im, Complex.im_sum] using congrArg Complex.im (hz B))
  exact Complex.ext hre (by rw [Complex.ofReal_im]; simpa [patchCoeff] using him)

def randomCoeff (A : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  patchCoeff (unitPatchNorm (gaussianGraphRows x)) A

theorem randomCoeff_eq (A : Finset V) (x : gaussianGraphSamples G D 1) :
    (randomCoeff A x : ℂ) =
      doubleContraction (profile A (fun v ↦ siteFluctuation v (x v))) /
        (D : ℂ) ^ Fintype.card (Edge G) := by
  refine complex_coefficient _ (fun B ↦ doubleContraction (profile B
    (fun v ↦ siteFluctuation v (x v))) / (D : ℂ) ^ Fintype.card (Edge G)) ?_ A
  intro B
  rw [norm_contraction, profile_expansion (fun v ↦ siteFluctuation v (x v)), Finset.sum_div]

end PEPSProofs.AmplitudeFinitePowers

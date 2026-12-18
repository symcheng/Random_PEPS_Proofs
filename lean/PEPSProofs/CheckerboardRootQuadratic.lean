import PEPSProofs.CheckerboardRootComparison
import PEPSProofs.CheckerboardSpectatorBound

/-! Pointwise control of the outcome probes by the weighted squared
Hilbert–Schmidt distance and the fourth powers of the root coordinates. -/

open MeasureTheory Matrix
open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv)
open scoped ComplexOrder ComplexConjugate Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}

theorem checkerboard_probe_abs_le (X : Matrix I I ℂ) (a : I → ℂ) :
    |(X * vecMulVec a (star a)).trace.re| ≤
      Real.sqrt (frobeniusNormSq X) * ∑ i, ‖a i‖ ^ 2 := by
  let B := vecMulVec a (star a)
  have hB : B.PosSemidef := posSemidef_vecMulVec_self_star _
  have ht : B.trace.re = ∑ i, ‖a i‖ ^ 2 := by
    simp [B, trace, vecMulVec, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum]
  refine (Complex.abs_re_le_norm (X * B).trace).trans ?_
  rw [← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (checkerboard_sqrt_frobeniusNormSq_le_trace _ hB) (Real.sqrt_nonneg _))
  have hh := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq Xᴴ B
  have ha : frobeniusNormSq Xᴴ = frobeniusNormSq X := by
    unfold frobeniusNormSq
    rw [frobenius_norm_conjTranspose]
  rw [conjTranspose_conjTranspose, ha] at hh
  rw [← Real.sqrt_mul (show 0 ≤ frobeniusNormSq X from sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hh

theorem checkerboard_probe_quadratic (ht : 0 < t) (X : Matrix I I ℂ) (a : I → ℂ) :
    |(X * vecMulVec a (star a)).trace.re| ≤
      t ^ 2 * (∑ i, ‖a i‖ ^ 4) + Fintype.card I * (frobeniusNormSq X / t ^ 2) := by
  refine (checkerboard_probe_abs_le X a).trans ?_
  have h (i : I) : Real.sqrt (frobeniusNormSq X) * ‖a i‖ ^ 2 ≤
      t ^ 2 * ‖a i‖ ^ 4 + frobeniusNormSq X / t ^ 2 := by
    let s := Real.sqrt (frobeniusNormSq X)
    have he : s ^ 2 = frobeniusNormSq X := Real.sq_sqrt (sq_nonneg _)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < t ^ 2)]
    change (s * ‖a i‖ ^ 2 - t ^ 2 * ‖a i‖ ^ 4) * t ^ 2 ≤ _
    nlinarith only [he, sq_nonneg (s - t ^ 2 * ‖a i‖ ^ 2),
      mul_nonneg (show 0 ≤ s from Real.sqrt_nonneg _) (sq_nonneg (t * ‖a i‖))]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

variable {p : ℕ} [NeZero p]
variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H M : Finset (TorusVertex L L)} {v : TorusVertex L L}

def checkerboardRootCavity (A : SquareTorusRows L D p) (H : Finset TV) (h : H → Fin p)
    (v : TV) (M : Finset TV) :=
  cavityState (activityOperators (bornDefectRows A H h) (M.erase v)) v

theorem frozenInsertion_eq_probe (hD : D ≠ 0) (A : SquareTorusRows L D p)
    (h : H → Fin p) (hfresh : v ∉ H) (M : Finset TV) (b : Fin p) :
    frozenInsertion A H h v M b =
      (checkerboardRootCavity A H h v M * vecMulVec (A v b) (star (A v b))).trace.re := by
  let B := bornDefectRows A H h
  let Y := bornDefectRows B {v} (fun _ ↦ b)
  have hOp : activityOperators Y (M.erase v) = activityOperators B (M.erase v) := by
    funext w
    by_cases hw : w ∈ M.erase v
    · have he : Y w = B w := by
        funext i
        simp [Y, bornDefectRows, (Finset.mem_erase.mp hw).1]
      simp [activityOperators, hw, activeGram, he]
    simp [activityOperators, hw]
  have hg : activeGram Y v = vecMulVec (A v b) (star (A v b)) := by
    ext i j
    have hrow := bornDefectRows_gram (NeZero.ne p) B {v} (fun _ ↦ b)
      ⟨v, Finset.mem_singleton_self v⟩ i j
    simpa [B, bornDefectRows, hfresh, vecMulVec, Y] using hrow
  change partialContraction Y (insert v (M.erase v)) / partialContraction Y (M.erase v) = _
  rw [activity_readout_eq_cavityTrace _ _ _ (Finset.notMem_erase v M) hD, hOp, hg]
  rfl

def checkerboardRootFourth (A : SquareTorusRows L D p) (v : TV) :=
  (∑ b, ∑ i, ‖A v b i‖ ^ 4) / (p : ℝ)

def checkerboardRootSquare (A : SquareTorusRows L D p) (H : Finset TV) (h : H → Fin p)
    (v : TV) (M : Finset TV) :=
  frobeniusNormSq (checkerboardRootCavity A H h v Finset.univ - checkerboardRootCavity A H h v M)

variable [Fact (2 < L)]

omit [NeZero p] in
theorem checkerboard_root_card (D : ℕ) (v : TV) :
    Fintype.card (SiteIndex (TG) D v) = D ^ 4 := by
  let e : SiteIndex (TG) D v ≃ (Fin 4 → Fin D) :=
    (torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl (Fin D))
  simpa using Fintype.card_congr e

theorem checkerboard_root_quadratic (hD : D ≠ 0) (A : SquareTorusRows L D p)
    (h : H → Fin p) (hfresh : v ∉ H) (M : Finset TV) (ht : 0 < t) :
    checkerboardRootDifference A H h v M ≤
      bornHistoryMass A H (Finset.univ.erase v) h *
        (t ^ 2 * checkerboardRootFourth A v +
          (D : ℝ) ^ 4 * (checkerboardRootSquare A H h v M / t ^ 2)) := by
  let X := checkerboardRootCavity A H h v Finset.univ - checkerboardRootCavity A H h v M
  have hbound (b : Fin p) : |frozenInsertion A H h v Finset.univ b - frozenInsertion A H h v M b| ≤
      t ^ 2 * (∑ i, ‖A v b i‖ ^ 4) + (D : ℝ) ^ 4 * (checkerboardRootSquare A H h v M / t ^ 2) := by
    rw [frozenInsertion_eq_probe hD A h hfresh, frozenInsertion_eq_probe hD A h hfresh,
      ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul]
    simpa only [checkerboard_root_card, Nat.cast_pow] using! checkerboard_probe_quadratic ht X (A v b)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  unfold checkerboardRootDifference
  refine mul_le_mul_of_nonneg_left ?_ (bornHistoryMass_nonneg _ _ _ _)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    (fun b _ ↦ hbound b)) (Nat.cast_nonneg p)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hp, mul_div_assoc]
  rfl

def checkerboardCavityError (A : SquareTorusRows L D p) (H : Finset TV) (v : TV)
    (M : Finset TV) :=
  ∑ h : H → Fin p, bornHistoryMass A H (Finset.univ.erase v) h *
    checkerboardRootSquare A H h v M

theorem checkerboard_root_sum_le (hD : D ≠ 0) (A : SquareTorusRows L D p)
    (hfresh : v ∉ H) (M : Finset TV) (ht : 0 < t)
    (hRaw : 0 < partialContraction A (Finset.univ.erase v)) :
    (∑ h : H → Fin p, checkerboardRootDifference A H h v M) / t ≤
      t * checkerboardRootFourth A v +
        ((D : ℝ) ^ 4 / t ^ 3) * checkerboardCavityError A H v M := by
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    (fun h _ ↦ checkerboard_root_quadratic hD A h hfresh M ht)) ht.le).trans_eq ?_
  have hr (h : H → Fin p) : bornHistoryMass A H (Finset.univ.erase v) h *
      ((D : ℝ) ^ 4 * (checkerboardRootSquare A H h v M / t ^ 2)) =
      ((D : ℝ) ^ 4 / t ^ 2) * (bornHistoryMass A H (Finset.univ.erase v) h *
        checkerboardRootSquare A H h v M) := by ring
  simp only [mul_add, Finset.sum_add_distrib, hr]
  rw [← Finset.sum_mul, sum_bornHistoryMass _ (NeZero.ne p) _ _ hRaw.ne', ← Finset.mul_sum]
  unfold checkerboardCavityError
  field_simp

open QICLean.ComplexGaussian

omit [NeZero p] [Fact (2 < L)] in
theorem checkerboard_entry_fourth (v : TV) (b : Fin p) (i : SiteIndex (TG) D v) :
    let μ := gaussianGraphLaw (TG) D p
    let f (z : gaussianGraphSamples (TG) D p) := ‖gaussianGraphRows z v b i‖ ^ 4
    Integrable f μ ∧ (∫ z, f z ∂μ) = 2 := by
  intro μ f
  let k := (b, Fintype.equivFin _ i)
  let g (x : gaussianGraphSiteSample (TG) D p v) := ‖coordinate k x‖ ^ 4
  have hg : (∫ x, g x ∂gaussianGraphSiteLaw (TG) D p v) = 2 :=
    integral_coordinate_norm_four k
  have hi : Integrable g (gaussianGraphSiteLaw (TG) D p v) := by
    by_contra hh
    exact (by norm_num : (2 : ℝ) ≠ 0) (hg.symm.trans (integral_undef hh))
  have hp : MeasurePreserving (fun z ↦ z v) μ (gaussianGraphSiteLaw (TG) D p v) :=
    measurePreserving_eval _ v
  have hm := hi.aestronglyMeasurable
  rw [← hp.map_eq] at hm hg hi
  rw [integral_map hp.measurable.aemeasurable hm] at hg
  exact ⟨(integrable_map_measure hm hp.measurable.aemeasurable).mp hi, hg⟩

theorem checkerboard_fourth_mean (D p : ℕ) [NeZero p] (v : TV) :
    let μ := gaussianGraphLaw (TG) D p
    let S (z : gaussianGraphSamples (TG) D p) := checkerboardRootFourth (gaussianGraphRows z) v
    Integrable S μ ∧ (∫ z, S z ∂μ) = (D : ℝ) ^ 4 * 2 := by
  intro μ S
  have hi (b : Fin p) : Integrable (fun z ↦ ∑ i, ‖gaussianGraphRows z v b i‖ ^ 4) μ :=
    integrable_finsetSum _ (fun i _ ↦ (checkerboard_entry_fourth v b i).1)
  refine ⟨(integrable_finsetSum _ (fun b _ ↦ hi b)).div_const _, ?_⟩
  unfold S checkerboardRootFourth
  rw [integral_div, integral_finsetSum _ (fun b _ ↦ hi b)]
  have he (b : Fin p) :
      (∫ z, ∑ i, ‖gaussianGraphRows z v b i‖ ^ 4 ∂μ) = (D : ℝ) ^ 4 * 2 := by
    rw [integral_finsetSum _ (fun i _ ↦ (checkerboard_entry_fourth v b i).1)]
    simp only [(checkerboard_entry_fourth (D := D) v b _).2, Finset.sum_const, Finset.card_univ,
      checkerboard_root_card, nsmul_eq_mul, Nat.cast_pow]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne p)

/-- Any scale t > 0 is allowed. The factor on the cavity error is cubic in
1/t, so a quarter of its exponential rate suffices for the sampler. -/
theorem checkerboard_TV_of_cavity (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset TV) (hv : v ∈ M) (hfresh : v ∉ H) (ht : 0 < t) :
    let μ := gaussianGraphLaw (TG) D p
    let X (z : gaussianGraphSamples (TG) D p) := checkerboardCavityError (gaussianGraphRows z) H v M
    Integrable X μ →
    (∫ z, ∑ h : H → Fin p, checkerboardFrozenHistoryError (gaussianGraphRows z) H h v M ∂μ) ≤
      t * ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2) +
        ((D : ℝ) ^ 4 / t ^ 3) * (∫ z, X z ∂μ) := by
  intro μ X hi
  let Y (z : gaussianGraphSamples (TG) D p) :=
    t * checkerboardRootFourth (gaussianGraphRows z) v + ((D : ℝ) ^ 4 / t ^ 3) * X z
  obtain ⟨hiS, hS⟩ := checkerboard_fourth_mean D p v
  have he := checkerboard_integrated_split hD hp H hv hfresh Y ht
    ((hiS.const_mul t).add (hi.const_mul _)) (by
      filter_upwards [gaussianGraph_partialContraction_ae_pos (G := TG) hD hp] with z hz
      exact checkerboard_root_sum_le hD _ hfresh M ht (hz _))
  refine he.trans_eq ?_
  unfold Y
  rw [integral_add (hiS.const_mul t) (hi.const_mul _), integral_const_mul, integral_const_mul,
    hS, mul_add, add_assoc]

/-- The remaining local input. Only active ball radii and prefixes in
the chosen color occur. The weight uses the root-deleted full network. -/
def CheckerboardCavityDecay (L D p : ℕ) [NeZero L] [Fact (1 < L)]
    (color : Set (TorusVertex L L)) (C β : ℝ) : Prop :=
  ∀ r, checkerboardUseBall L r →
    ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L),
      (↑H : Set (TorusVertex L L)) ⊆ color → v ∈ color → v ∉ H →
      let G := torusGraph L L
      let X (z : gaussianGraphSamples G D p) :=
        checkerboardCavityError (gaussianGraphRows z) H v (checkerboardBallMask v r)
      Integrable X (gaussianGraphLaw G D p) ∧
        (∫ z, X z ∂gaussianGraphLaw G D p) ≤ C * Real.exp (-β) ^ r

theorem checkerboard_joint_of_cavity (hD : 2 ≤ D) (hp : 1 < p)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    (hd : CheckerboardCavityDecay L D p color C β) :
    CheckerboardJointGuarantee L D p color
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 + (D : ℝ) ^ 4 * C) (β / 4) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  apply checkerboard_joint_of_step hD (by positivity) (by positivity)
  intro r hr H v hH hv hfresh
  let t := Real.exp (-(β / 4)) ^ r
  have ht : 0 < t := pow_pos (Real.exp_pos _) _
  have he : Real.exp (-β) ^ r = t ^ 4 := by
    unfold t
    have hfour : Real.exp (-(β / 4)) ^ 4 = Real.exp (-β) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [pow_right_comm, hfour]
  obtain ⟨hi, hb⟩ := hd r hr H v hH hv hfresh
  rw [he] at hb
  refine (checkerboard_TV_of_cavity (by omega : D ≠ 0) hp H (mask_omitted v r).1
    hfresh ht hi).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (D : ℝ) ^ 4 / t ^ 3))).trans_eq ?_
  change t * _ + _ = _ * t
  field_simp

end PEPSProofs.ReadoutBorn

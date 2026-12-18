import PEPSProofs.AdaptiveSequentialSampling

/-! Frozen-history outcome symmetry for sharp Gaussian Born sampling. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] in
private theorem bornDefectRows_bornPermuteRows (e : V → Equiv.Perm (Fin p)) (A : SiteRows G D p)
    (H : Finset V) (h : H → Fin p) :
    bornDefectRows (bornPermuteRows e A) H h =
      bornPermuteRows e (bornDefectRows A H (fun u ↦ (e u.val).symm (h u))) := by
  funext v s
  by_cases hv : v ∈ H <;> simp [bornDefectRows, bornPermuteRows, hv]

/-- The weight of one next outcome on an arbitrary active mask. -/
def checkerboardFrozenWeight (A : SiteRows G D p) (H : Finset V) (h : H → Fin p)
    (v : V) (U : Finset V) (b : Fin p) : ℝ :=
  partialContraction (bornDefectRows (bornDefectRows A H h) {v} (fun _ ↦ b)) U

theorem checkerboardFrozenWeight_bornHistorySwap (A : SiteRows G D p)
    (H : Finset V) (ref y : H → Fin p) (v : V) (hv : v ∉ H) (U : Finset V) (b : Fin p) :
    checkerboardFrozenWeight (bornPermuteRows (bornHistorySwap ref y) A) H ref v U b =
      checkerboardFrozenWeight A H y v U b := by
  let e := bornHistorySwap ref y
  have hPrev : (fun u : H ↦ (e u.val).symm (ref u)) = y := by
    funext u
    simp [e, bornHistorySwap, u.property]
  have hNew : (fun u : ({v} : Finset V) ↦ (e u.val).symm b) = fun _ ↦ b := by
    funext u
    have hu : u.val = v := Finset.mem_singleton.mp u.property
    simp [e, bornHistorySwap, hu, hv]
  unfold checkerboardFrozenWeight
  rw [bornDefectRows_bornPermuteRows, hPrev, bornDefectRows_bornPermuteRows, hNew,
    partialContraction_bornPermuteRows]

/-- One contribution to the true-prefix mean of the local TV error. -/
def checkerboardFrozenHistoryError (A : SiteRows G D p) (H : Finset V) (h : H → Fin p)
    (v : V) (U : Finset V) : ℝ :=
  bornHistoryMass A H Finset.univ h *
    finiteTV (normalizedMass (checkerboardFrozenWeight A H h v Finset.univ))
      (normalizedMass (checkerboardFrozenWeight A H h v U))

theorem checkerboardFrozenHistoryError_bornHistorySwap (A : SiteRows G D p)
    (H : Finset V) (ref y : H → Fin p) (v : V) (hv : v ∉ H) (U : Finset V) :
    checkerboardFrozenHistoryError (bornPermuteRows (bornHistorySwap ref y) A) H ref v U =
      checkerboardFrozenHistoryError A H y v U := by
  have hw (M : Finset V) :
      checkerboardFrozenWeight (bornPermuteRows (bornHistorySwap ref y) A) H ref v M =
        checkerboardFrozenWeight A H y v M :=
    funext (checkerboardFrozenWeight_bornHistorySwap A H ref y v hv M)
  simp only [checkerboardFrozenHistoryError, bornHistoryMass_bornHistorySwap, hw]

/-- The same relabeling exchanges histories in the full and the ball
contraction and preserves the Gaussian input measure. -/
theorem checkerboardFrozenHistoryError_integral_eq (H : Finset V) (ref y : H → Fin p)
    (v : V) (hv : v ∉ H) (U : Finset V) :
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H ref v U ∂gaussianGraphLaw G D p) =
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v U ∂gaussianGraphLaw G D p) := by
  let e := bornHistorySwap ref y
  let F (z : gaussianGraphSamples G D p) :=
    checkerboardFrozenHistoryError (gaussianGraphRows z) H ref v U
  calc
    _ = ∫ z, F (bornPermuteSample e z) ∂gaussianGraphLaw G D p :=
      ((bornPermuteSample_measurePreserving (G := G) (D := D) e).integral_comp' F).symm
    _ = _ := by
      simp only [F, gaussianGraphRows_bornPermuteSample, e,
        checkerboardFrozenHistoryError_bornHistorySwap _ _ _ _ _ hv]

variable [NeZero p]

/-- Both conditional weight families are measurable and almost surely
positive, so the history-weighted TV error is bounded and integrable. -/
theorem checkerboardFrozenHistoryError_integrable (hD : D ≠ 0)
    (H : Finset V) (h : H → Fin p) (v : V) (hv : v ∉ H) (U : Finset V) :
    Integrable (fun z ↦ checkerboardFrozenHistoryError (gaussianGraphRows z) H h v U)
      (gaussianGraphLaw G D p) := by
  let S := insert v H
  let label (b : Fin p) (w : S) : Fin p :=
    if hw : w.val ∈ H then h ⟨w.val, hw⟩ else b
  have hRows (A : SiteRows G D p) (b : Fin p) :
      bornDefectRows (bornDefectRows A H h) {v} (fun _ ↦ b) = bornDefectRows A S (label b) := by
    funext w a
    by_cases hwv : w = v
    · subst w
      simp [bornDefectRows, S, label, hv]
    · by_cases hw : w ∈ H
      · simp [bornDefectRows, S, label, hwv, hw]
      · simp [bornDefectRows, S, hwv, hw]
  have hWeight (M : Finset V) (b : Fin p) :
      Measurable (fun z : gaussianGraphSamples G D p ↦ checkerboardFrozenWeight (gaussianGraphRows z)
        H h v M b) := by
    simpa only [checkerboardFrozenWeight, hRows] using
      measurable_gaussianGraph_bornDefectContraction (G := G) (D := D) S M (label b)
  have hMeas : Measurable (fun z : gaussianGraphSamples G D p ↦
      checkerboardFrozenHistoryError (gaussianGraphRows z) H h v U) := by
    unfold checkerboardFrozenHistoryError finiteTV normalizedMass
    apply (measurable_gaussianGraph_bornHistoryMass (G := G) (D := D) H Finset.univ h).mul
    refine (Finset.measurable_fun_sum _ fun b _ ↦ ?_).div_const _
    have hNorm (M : Finset V) : Measurable (fun z : gaussianGraphSamples G D p ↦
        normalizedMass (checkerboardFrozenWeight (gaussianGraphRows z) H h v M) b) :=
      (hWeight M b).div (Finset.measurable_fun_sum _ fun a _ ↦ hWeight M a)
    exact continuous_abs.measurable.comp ((hNorm Finset.univ).sub (hNorm U))
  have hA := gaussianGraph_bornDefect_ae_pos (G := G) hD (NeZero.ne p) ∅ (fun _ ↦ 0)
  have hPos : ∀ᵐ z ∂gaussianGraphLaw G D p, ∀ b M,
      0 < checkerboardFrozenWeight (gaussianGraphRows z) H h v M b := by
    apply ae_all_iff.mpr
    intro b
    simpa only [checkerboardFrozenWeight, hRows] using
      gaussianGraph_bornDefect_ae_pos (G := G) hD (NeZero.ne p) S (label b)
  apply (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
  filter_upwards [hA, hPos] with z hz hP
  let A := gaussianGraphRows z
  let x := normalizedMass (checkerboardFrozenWeight A H h v Finset.univ)
  let y := normalizedMass (checkerboardFrozenWeight A H h v U)
  let t := bornHistoryMass A H Finset.univ h
  have hPosA : 0 < partialContraction A Finset.univ := by
    have hEmpty : bornDefectRows A ∅ (fun _ ↦ (0 : Fin p)) = A := by
      funext w a
      simp [bornDefectRows]
    have hFull := hz Finset.univ
    change 0 < partialContraction (bornDefectRows A ∅ (fun _ ↦ (0 : Fin p))) Finset.univ at hFull
    rwa [hEmpty] at hFull
  have ht : t ≤ 1 := by
    rw [← sum_bornHistoryMass A (NeZero.ne p) H Finset.univ hPosA.ne']
    exact Finset.single_le_sum (fun a _ ↦ bornHistoryMass_nonneg A H Finset.univ a)
      (Finset.mem_univ h)
  have htv : finiteTV x y ≤ 1 := by
    unfold finiteTV
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ ∑ b, (x b + y b) := Finset.sum_le_sum fun b _ ↦ by
        rw [abs_le]
        have hx := SequentialSampling.normalizedMass_pos _ (fun a ↦ hP a Finset.univ) b
        have hy := SequentialSampling.normalizedMass_pos _ (fun a ↦ hP a U) b
        change 0 < x b at hx
        change 0 < y b at hy
        constructor <;> linarith only [hx, hy]
      _ = 1 * 2 := by
        rw [Finset.sum_add_distrib,
          SequentialSampling.sum_normalizedMass _ (fun a ↦ hP a Finset.univ),
          SequentialSampling.sum_normalizedMass _ (fun a ↦ hP a U)]
        norm_num
  have htv₀ : 0 ≤ finiteTV x y :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  change ‖t * finiteTV x y‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bornHistoryMass_nonneg _ _ _ _) htv₀)]
  exact (mul_le_mul_of_nonneg_right ht htv₀).trans (by simpa only [one_mul] using htv)

/-- A bound on the total true-history error gives a bound for each
fixed prefix with the exact inverse count of possible histories. -/
theorem checkerboardFrozenHistoryError_integral_le (H : Finset V) (h : H → Fin p)
    (v : V) (hv : v ∉ H) (U : Finset V) {B : ℝ}
    (hInt : ∀ y : H → Fin p, Integrable
      (fun z ↦ checkerboardFrozenHistoryError (gaussianGraphRows z) H y v U) (gaussianGraphLaw G D p))
    (hMean : (∫ z, ∑ y : H → Fin p, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v U
      ∂gaussianGraphLaw G D p) ≤ B) :
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H h v U
      ∂gaussianGraphLaw G D p) ≤ B / (p : ℝ) ^ H.card := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  apply (le_div_iff₀ (pow_pos hp H.card)).mpr
  rw [integral_finsetSum _ (fun y _ ↦ hInt y)] at hMean
  have hSame (y : H → Fin p) :
      (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v U ∂gaussianGraphLaw G D p) =
      (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H h v U ∂gaussianGraphLaw G D p) :=
    checkerboardFrozenHistoryError_integral_eq _ _ _ _ hv _
  simp_rw [hSame] at hMean
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_comm] using hMean

end PEPSProofs.ReadoutBorn

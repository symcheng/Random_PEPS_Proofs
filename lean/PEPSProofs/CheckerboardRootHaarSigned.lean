import PEPSProofs.CheckerboardSignedRayTransport

/-! Polarized Haar averaging of the actual physical row probes. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Read the root output against one Haar-rotated row probe. -/
def checkerboardRootHaarReadout {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ)
    (U : unitaryGroup (Fin n) ℂ) : ℂ :=
  (X * (U.val * H * (star U).val)).trace

/-- Rotating a root probe is equivalent to conjugating the root output
by the adjoint Haar unitary. -/
theorem checkerboardRootHaarReadout_eq_conjugated {n : ℕ}
    (X H : Matrix (Fin n) (Fin n) ℂ) (U : unitaryGroup (Fin n) ℂ) :
    checkerboardRootHaarReadout X H U = (U.valᴴ * X * U.val * H).trace := by
  change (X * (U.val * H * U.valᴴ)).trace = _
  calc
    _ = ((X * U.val) * H * U.valᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U.valᴴ * (X * U.val) * H).trace := Matrix.trace_mul_cycle _ _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem checkerboardRootHaarReadout_add {n : ℕ} (X Y H : Matrix (Fin n) (Fin n) ℂ)
    (U : unitaryGroup (Fin n) ℂ) :
    checkerboardRootHaarReadout (X + Y) H U = checkerboardRootHaarReadout X H U + checkerboardRootHaarReadout Y H U := by
  simp only [checkerboardRootHaarReadout, Matrix.add_mul, Matrix.trace_add]

private theorem trace_traceless_pair {n : ℕ} [NeZero n] (hn : 0 < n) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace =
      (X * Y).trace - (n : ℂ)⁻¹ * (X.trace * Y.trace) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Matrix.tracelessPart, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

private theorem trace_conj_real {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    conj X.trace = X.trace := by
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hX.eq]

private theorem centeredGramPolarization {n : ℕ} [NeZero n] (hn : 0 < n)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    let E (A : Matrix (Fin n) (Fin n) ℂ) := ‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (n : ℝ)
    E (X + Y) - E X - E Y =
      2 * (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace.re := by
  intro E
  have hXY (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
      ‖A‖ ^ 2 = (A * A).trace.re := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hA.eq]
  have hGram : ‖X + Y‖ ^ 2 - ‖X‖ ^ 2 - ‖Y‖ ^ 2 = 2 * (X * Y).trace.re := by
    rw [hXY _ (hX.add hY), hXY X hX, hXY Y hY]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      Matrix.trace_mul_comm Y X]
    ring
  have hTrace : ‖(X + Y).trace‖ ^ 2 - ‖X.trace‖ ^ 2 - ‖Y.trace‖ ^ 2 =
      2 * (X.trace * Y.trace).re := by
    simp only [Matrix.trace_add, Complex.sq_norm, Complex.normSq_add, trace_conj_real Y hY]
    ring
  have hCenter : (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace.re =
      (X * Y).trace.re - (X.trace * Y.trace).re / (n : ℝ) := by
    rw [trace_traceless_pair hn, Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, div_eq_inv_mul]
  dsimp only [E]
  rw [hCenter]
  linarith only [hGram, congrArg (fun t : ℝ ↦ t / (n : ℝ)) hTrace,
    show (‖(X + Y).trace‖ ^ 2 - ‖X.trace‖ ^ 2 - ‖Y.trace‖ ^ 2) / (n : ℝ) =
      ‖(X + Y).trace‖ ^ 2 / (n : ℝ) - ‖X.trace‖ ^ 2 / (n : ℝ) - ‖Y.trace‖ ^ 2 / (n : ℝ) by
      simp only [sub_div],
    show (2 * (X.trace * Y.trace).re) / (n : ℝ) = 2 * ((X.trace * Y.trace).re / (n : ℝ)) by ring]

set_option maxHeartbeats 950000 in
/-- Polarization of the two-copy Haar average keeps the signed cross
pairing, with the trace component removed on each root output. -/
theorem checkerboardRootHaar_polarization {n : ℕ} [NeZero n] (hn : 1 < n)
    (X Y H : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hH : H.IsHermitian) (hH₀ : H.trace = 0) :
    let f (U : unitaryGroup (Fin n) ℂ) := (checkerboardRootHaarReadout X H U * conj (checkerboardRootHaarReadout Y H U)).re
    Integrable f (unitaryHaar (Fin n)) ∧
      (∫ U, f U ∂unitaryHaar (Fin n)) =
        (‖H‖ ^ 2 / ((n : ℝ) ^ 2 - 1)) * (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace.re := by
  intro f
  let ν := unitaryHaar (Fin n)
  let s (A : Matrix (Fin n) (Fin n) ℂ) (U : unitaryGroup (Fin n) ℂ) := ‖checkerboardRootHaarReadout A H U‖ ^ 2
  have hS (A : Matrix (Fin n) (Fin n) ℂ) : Integrable (s A) ν :=
    FrontierHaar.integrable_haar_squared_readout A H
  have hPoint : (fun U ↦ (1 / 2 : ℝ) * (s (X + Y) U - s X U - s Y U)) = f := by
    funext U
    dsimp only [s, f]
    rw [checkerboardRootHaarReadout_add]
    simp only [Complex.sq_norm, Complex.normSq_add]
    ring
  have hf : Integrable f ν := hPoint ▸ ((((hS (X + Y)).sub (hS X)).sub (hS Y)).const_mul (1 / 2 : ℝ))
  refine ⟨hf, ?_⟩
  have hSub : (∫ U, s (X + Y) U - s X U - s Y U ∂ν) =
      (∫ U, s (X + Y) U ∂ν) - (∫ U, s X U ∂ν) - ∫ U, s Y U ∂ν := by
    have h₁ := integral_sub ((hS (X + Y)).sub (hS X)) (hS Y)
    have h₂ := integral_sub (hS (X + Y)) (hS X)
    simpa only [Pi.sub_apply, h₂] using h₁
  rw [← hPoint, integral_const_mul, hSub]
  have hIntExact (A : Matrix (Fin n) (Fin n) ℂ) : (∫ U, s A U ∂ν) =
      (‖H‖ ^ 2 / ((n : ℝ) ^ 2 - 1)) * (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (n : ℝ)) :=
    FrontierHaar.haar_squared_traceless_readout hn A H hH hH₀
  rw [hIntExact (X + Y), hIntExact X, hIntExact Y]
  have hPol := centeredGramPolarization (zero_lt_one.trans hn) X Y hX hY
  ring_nf at hPol ⊢
  linear_combination (‖H‖ ^ 2 * ((n : ℝ) ^ 2 - 1)⁻¹ / 2) * hPol


open FrontierTracelessBasis (Direction numberedObservable)

set_option maxHeartbeats 950000 in
/-- Summing the actual product traceless coordinates on the root cut
gives the paper's full row Haar factor. -/
theorem checkerboardRootHaar_numbered_probe_sum {D a o : ℕ} [NeZero D] [NeZero (a * D ^ o)]
    (ho : 0 < o) (hk : 1 < a * D ^ o)
    (X Y : Matrix (Fin (a * D ^ o)) (Fin (a * D ^ o)) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    let k := a * D ^ o
    let H (q : Fin o → Direction D) := FrontierHaar.bathLift a (numberedObservable q)
    let f (U : unitaryGroup (Fin k) ℂ) :=
      ∑ q, (checkerboardRootHaarReadout X (H q) U * conj (checkerboardRootHaarReadout Y (H q) U)).re
    Integrable f (unitaryHaar (Fin k)) ∧
      (∫ U, f U ∂unitaryHaar (Fin k)) =
        ((a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / ((k : ℝ) ^ 2 - 1)) *
          (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace.re := by
  intro k H f
  have hP (q : Fin o → Direction D) := checkerboardRootHaar_polarization hk X Y (H q) hX hY
    (FrontierHaar.bathLift_isHermitian a (FrontierTracelessBasis.numberedObservable_hermitian q))
    (by simp only [H, FrontierHaar.bathLift_trace, FrontierTracelessBasis.numberedObservable_trace ho, mul_zero])
  have hI : Integrable f (unitaryHaar (Fin k)) := integrable_finsetSum _ fun q _ ↦ (hP q).1
  refine ⟨hI, ?_⟩
  dsimp only [f]
  rw [integral_finsetSum _ (fun q _ ↦ (hP q).1)]
  simp_rw [(hP _).2, H, FrontierHaar.bathLift_frobenius_sq,
    FrontierTracelessBasis.numberedObservable_frobenius_sq, mul_one]
  rw [Finset.sum_const, Finset.card_univ, FrontierTracelessBasis.card_product_directions,
    nsmul_eq_mul, Nat.cast_pow]
  ring


section ActualRows

open FrontierParseval (readRight)

variable {I R : Type*} [Fintype I] [Fintype R]

omit [Fintype I] in
theorem readRight_isHermitian (T : Matrix (I × R) (I × R) ℂ) (hT : T.IsHermitian)
    (F : Matrix R R ℂ) (hF : F.IsHermitian) : (readRight T F).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, FrontierParseval.readRight_apply, Complex.star_def, map_sum,
    map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hT' : conj (T (j, s) (i, r)) = T (i, r) (j, s) :=
    congrFun (congrFun hT.eq (i, r)) (j, s)
  have hF' : conj (F r s) = F s r := congrFun (congrFun hF.eq s) r
  rw [hT', hF']

private theorem rowOutput_isHermitian {k : ℕ} (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (g : Sample (Fin k × I)) : (deletionRowOutput A g).IsHermitian := by
  change (deletionRowOutput A g)ᴴ = _
  simp only [deletionRowOutput, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, star_trivial, hA.eq, Matrix.mul_assoc]

private theorem trace_im_zero_of_isHermitian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    X.trace.im = 0 := by
  have h := congrArg Complex.im (trace_conj_real X hX)
  rw [Complex.conj_im] at h
  linarith only [h]

set_option maxHeartbeats 950000 in
/-- For one actual spectator probe, the root Haar average of the signed
row-output summand equals the traceless Wick pairing. All three scalar
normalizers use their original same-draw root readouts. -/
theorem checkerboardRootHaar_rectangular_signed_sum {D a a₀ o : ℕ}
    [NeZero D] [NeZero (a * D ^ o)] (ho : 0 < o) (hk : 1 < a * D ^ o)
    (g : Sample (Fin (a * D ^ o) × I)) (g₀ : Sample (Fin (a₀ * D ^ o) × I))
    (T T' T₀ : Matrix (I × R) (I × R) ℂ) (hT : T.PosSemidef) (hT' : T'.PosSemidef)
    (F : Matrix R R ℂ) (hF : F.IsHermitian) :
    let k := a * D ^ o
    let X := deletionRowOutput (readRight (T - T') F) g
    let Y := deletionRowOutput (readRight T' F) g
    let d := (deletionRowOutput (partialTraceRight (T - T')) g).trace
    let z := (deletionRowOutput (partialTraceRight T) g).trace.re
    let z' := (deletionRowOutput (partialTraceRight T') g).trace.re
    let z₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
    let H (q : Fin o → Direction D) := FrontierHaar.bathLift a (numberedObservable q)
    let f (U : unitaryGroup (Fin k) ℂ) :=
      ∑ q, (d * conj (checkerboardRootHaarReadout X (H q) U) * checkerboardRootHaarReadout Y (H q) U).re / (z * z₀ * z')
    Integrable f (unitaryHaar (Fin k)) ∧
      (∫ U, f U ∂unitaryHaar (Fin k)) =
        (((a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / ((k : ℝ) ^ 2 - 1)) *
          (d * (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace).re) / (z * z₀ * z') := by
  intro k X Y d z z' z₀ H f
  let ν := unitaryHaar (Fin k)
  have hX : X.IsHermitian :=
    rowOutput_isHermitian _ (readRight_isHermitian _ (hT.isHermitian.sub hT'.isHermitian) F hF) g
  have hY : Y.IsHermitian := rowOutput_isHermitian _ (readRight_isHermitian _ hT'.isHermitian F hF) g
  have hΔ : (partialTraceRight (T - T')).IsHermitian := by
    have hSub : partialTraceRight (T - T') = partialTraceRight T - partialTraceRight T' := by
      ext i j
      simp only [Matrix.partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [hSub]
    exact hT.partialTraceRight.isHermitian.sub hT'.partialTraceRight.isHermitian
  have hdIm : d.im = 0 := trace_im_zero_of_isHermitian _ (rowOutput_isHermitian _ hΔ g)
  have hd : d = (d.re : ℂ) := Complex.ext rfl (by simp only [Complex.ofReal_im, hdIm])
  let q (U : unitaryGroup (Fin k) ℂ) :=
    ∑ j : Fin o → Direction D, (checkerboardRootHaarReadout Y (H j) U * conj (checkerboardRootHaarReadout X (H j) U)).re
  have hEq : f = fun U ↦ (d.re / (z * z₀ * z')) * q U := by
    funext U
    dsimp only [f, q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_right_comm d, mul_assoc d, hd, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hHaar := checkerboardRootHaar_numbered_probe_sum ho hk Y X hY hX
  rw [hEq]
  refine ⟨hHaar.1.const_mul _, ?_⟩
  rw [integral_const_mul, hHaar.2, Matrix.trace_mul_comm (Matrix.tracelessPart Y),
    hd, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

end ActualRows


section ExteriorWeight

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The true history tilt of the smaller cut, evaluated on the exterior
variables alone. The absent root coordinate is filled with zero. -/
def checkerboardExteriorBornWeight (c : Cut G) (x : V) (H U : Finset V) (h : H → Fin p)
    (r : gaussianGraphOutsideSamples G D p x) : ℝ :=
  bornTiltWeight (gaussianGraphRows ((gaussianGraphSplit G D p x).symm (r, 0)))
    H (U \ (c.fullDeletion x).removed) h

private theorem checkerboardExteriorBornWeight_off_root (c : Cut G) (x : V) (hD : D ≠ 0)
    (H U : Finset V) (h : H → Fin p) (A B : SiteRows G D p) (hAB : ∀ w ≠ x, A w = B w) :
    bornTiltWeight A H (U \ (c.fullDeletion x).removed) h =
      bornTiltWeight B H (U \ (c.fullDeletion x).removed) h := by
  let d := c.fullDeletion x
  have hd (w : d.Remaining) : w.val ≠ x :=
    fun e ↦ w.property (e.symm ▸ Finset.mem_insert_self x c.removed)
  have hBase : d.cutGram A U = d.cutGram B U := by
    simp only [Cut.cutGram, d.cutAmplitude_congr (fun w ↦ hAB w.val (hd w)) (fun _ ↦ Iff.rfl)]
  have hDefect : d.cutGram (bornDefectRows A H h) U = d.cutGram (bornDefectRows B H h) U := by
    have hDefectRows (w : d.Remaining) : bornDefectRows A H h w.val = bornDefectRows B H h w.val := by
      funext s
      simp only [bornDefectRows, hAB w.val (hd w)]
    simp only [Cut.cutGram, d.cutAmplitude_congr hDefectRows (fun _ ↦ Iff.rfl)]
  rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio hD (c.fullDeletion x),
    partialContraction_ratio_eq_cutGram_trace_ratio hD (c.fullDeletion x), hBase, hDefect]

/-- The actual true-prefix Born weight for the deleted cut is unaffected
by the fresh tensor, including when that tensor was already measured. -/
theorem checkerboardExteriorBornWeight_eq (c : Cut G) (x : V) (hD : D ≠ 0)
    (H U : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h =
      checkerboardExteriorBornWeight c x H U h ((gaussianGraphSplit G D p x z).1) := by
  let e := gaussianGraphSplit G D p x
  change bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h =
    bornTiltWeight (gaussianGraphRows (e.symm ((e z).1, 0))) H (U \ (c.fullDeletion x).removed) h
  apply checkerboardExteriorBornWeight_off_root c x hD H U h
  intro w hw
  have hSite : e.symm ((e z).1, 0) w = z w := by
    rw [splitFreshVertex_symm_off_root x ((e z).1, 0) ⟨w, hw⟩]
    rfl
  funext s i
  simp only [gaussianGraphRows, hSite]

theorem measurable_checkerboardExteriorBornWeight (c : Cut G) (x : V) (H U : Finset V)
    (h : H → Fin p) :
    Measurable (checkerboardExteriorBornWeight (G := G) (D := D) c x H U h) :=
  (measurable_gaussianGraph_bornTiltWeight H (U \ (c.fullDeletion x).removed) h).comp
    ((gaussianGraphSplit G D p x).symm.measurable.comp (measurable_id.prodMk measurable_const))

theorem checkerboardExteriorBornWeight_nonneg (c : Cut G) (x : V) (H U : Finset V)
    (h : H → Fin p) (r : gaussianGraphOutsideSamples G D p x) :
    0 ≤ checkerboardExteriorBornWeight c x H U h r :=
  bornTiltWeight_nonneg _ _ _ _

set_option maxHeartbeats 1100000 in
/-- The actual Born tilt has total mass one on the exterior Gaussian
space, for each fixed sharp history. -/
theorem checkerboardExteriorBornWeight_integral (c : Cut G) (x : V) (hD : D ≠ 0)
    (hp : 1 < p) (H U : Finset V) (h : H → Fin p) :
    let w := checkerboardExteriorBornWeight c x H U h
    let ν := gaussianGraphOutsideLaw G D p x
    Integrable w ν ∧ (∫ r, w r ∂ν) = 1 := by
  intro w ν
  let R (z : gaussianGraphSamples G D p) := (gaussianGraphSplit G D p x z).1
  have hR : MeasurePreserving R (gaussianGraphLaw G D p) ν :=
    (measurePreserving_fst (μ := ν) (ν := gaussianGraphSiteLaw G D p x)).comp
      (gaussianGraphSplit_measurePreserving x)
  have hw := measurable_checkerboardExteriorBornWeight (G := G) (D := D) c x H U h
  have hw₀ : ∀ᵐ r ∂ν, 0 ≤ w r :=
    ae_of_all _ (checkerboardExteriorBornWeight_nonneg c x H U h)
  have hWhole := gaussianGraph_bornTiltWeight_lintegral (G := G) hD hp H (U \ (c.fullDeletion x).removed) h
  have hWeight : (∫⁻ r, ENNReal.ofReal (w r) ∂ν) = 1 := by
    let f (r : gaussianGraphOutsideSamples G D p x) := ENNReal.ofReal (w r)
    have hf : Measurable f := ENNReal.measurable_ofReal.comp hw
    calc
      _ = ∫⁻ z, f (R z) ∂gaussianGraphLaw G D p := (hR.lintegral_comp hf).symm
      _ = 1 := by
        dsimp only [f]
        simp_rw [show ∀ z, w (R z) =
          bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h from
          fun z ↦ (checkerboardExteriorBornWeight_eq c x hD H U h z).symm]
        exact hWhole
  have hInt : Integrable w ν :=
    (lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable hw₀).mp
      (by rw [hWeight]; exact ENNReal.one_ne_top)
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hw₀ hw.aestronglyMeasurable, hWeight, ENNReal.toReal_one]


set_option maxHeartbeats 1000000 in
/-- Combine a signed conditional estimate with its actual true-history
exterior weight. The two child squared errors are integrated against the
same Born tilt, as in the deletion recursion. -/
theorem checkerboardExteriorBornWeight_signed_bound (c : Cut G) (x : V) (H U : Finset V)
    (h : H → Fin p) {R S m : gaussianGraphOutsideSamples G D p x → ℝ}
    (hR₀ : ∀ r, 0 ≤ R r) (hS₀ : ∀ r, 0 ≤ S r) (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : Integrable (fun r ↦ checkerboardExteriorBornWeight c x H U h r * R r) (gaussianGraphOutsideLaw G D p x))
    (hS : Integrable (fun r ↦ checkerboardExteriorBornWeight c x H U h r * S r) (gaussianGraphOutsideLaw G D p x))
    (hBound : ∀ᵐ r ∂gaussianGraphOutsideLaw G D p x, |m r| ≤ C * (Real.sqrt (R r) * Real.sqrt (S r))) :
    let w := checkerboardExteriorBornWeight c x H U h
    let ν := gaussianGraphOutsideLaw G D p x
    Integrable (fun r ↦ w r * m r) ν ∧
      |∫ r, w r * m r ∂ν| ≤ C * (Real.sqrt (∫ r, w r * R r ∂ν) * Real.sqrt (∫ r, w r * S r ∂ν)) := by
  intro w ν
  let f (r : gaussianGraphOutsideSamples G D p x) := Real.sqrt (w r * R r)
  let g (r : gaussianGraphOutsideSamples G D p x) := Real.sqrt (w r * S r)
  have hw₀ : ∀ r, 0 ≤ w r := checkerboardExteriorBornWeight_nonneg c x H U h
  have hfSq (r : gaussianGraphOutsideSamples G D p x) : f r ^ 2 = w r * R r :=
    Real.sq_sqrt (mul_nonneg (hw₀ r) (hR₀ r))
  have hgSq (r : gaussianGraphOutsideSamples G D p x) : g r ^ 2 = w r * S r :=
    Real.sq_sqrt (mul_nonneg (hw₀ r) (hS₀ r))
  have hf : MemLp f 2 ν := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp_aemeasurable hR.aemeasurable).aestronglyMeasurable).mpr
    ((funext hfSq).symm ▸ hR)
  have hg : MemLp g 2 ν := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp_aemeasurable hS.aemeasurable).aestronglyMeasurable).mpr
    ((funext hgSq).symm ▸ hS)
  have hMain : ∀ᵐ r ∂ν, ‖w r * m r‖ ≤ C * (f r * g r) := by
    filter_upwards [hBound] with r hr
    have hProd : f r * g r = w r * (Real.sqrt (R r) * Real.sqrt (S r)) := by
      dsimp only [f, g]
      rw [Real.sqrt_mul (hw₀ r), Real.sqrt_mul (hw₀ r)]
      calc
        _ = (Real.sqrt (w r)) ^ 2 * (Real.sqrt (R r) * Real.sqrt (S r)) := by ring
        _ = _ := by rw [Real.sq_sqrt (hw₀ r)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ r), hProd, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hr (hw₀ r)
  have hfg := (hf.integrable_mul hg).const_mul C
  have hw := measurable_checkerboardExteriorBornWeight (G := G) (D := D) c x H U h
  have hInt : Integrable (fun r ↦ w r * m r) ν := hfg.mono' (hw.mul hm).aestronglyMeasurable hMain
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := f) (g := g) Real.HolderConjugate.two_two
    (ae_of_all _ (fun _ ↦ Real.sqrt_nonneg _)) (ae_of_all _ (fun _ ↦ Real.sqrt_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)
  refine ⟨hInt, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ r, ‖w r * m r‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ r, C * (f r * g r) ∂ν := integral_mono_ae hInt.norm hfg hMain
    _ = C * ∫ r, f r * g r ∂ν := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hfSq, hgSq] using hCS) hC


open FrontierFive (indexedObservable)
open FrontierParseval (readRight)

theorem indexedObservable_isHermitian {J : Type*} [Fintype J]
    (q : J → Direction D) : (indexedObservable q).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, indexedObservable, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  exact congrFun (congrFun (FrontierTracelessBasis.observable_hermitian (q l)).eq (i l)) (j l)

set_option maxHeartbeats 1400000 in
/-- On the actual measured cut, and for each indexed spectator probe,
independent root Haar averaging yields the centered Wick pairing times
the original true exterior prefix weight. -/
theorem checkerboardRootHaar_actual_cut_signed_sum [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U U' : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (ho : 0 < (c.profile x).1)
    (hk : 1 < D ^ (c.profile x).2 * D ^ (c.profile x).1)
    (z : gaussianGraphSamples G D p) (j : c.OtherSelectedEdge x → Direction D) :
    let d := c.fullDeletion x
    let o := (c.profile x).1
    let a := D ^ (c.profile x).2
    let k := a * D ^ o
    let A := gaussianGraphRows z
    let B := bornDefectRows A H h
    let T := checkerboardChildMarginal c x hx (d.cutState B U)
    let T' := checkerboardChildMarginal c x hx (d.cutState B U')
    let T₀ := checkerboardChildMarginal c x hx (d.cutState A U)
    let g := checkerboardSliceSample c x hx (h ⟨x, hxH⟩) (z x)
    let g₀ := checkerboardFullSample c x hx (z x)
    let X := deletionRowOutput (readRight (T - T') (indexedObservable j)) g
    let Y := deletionRowOutput (readRight T' (indexedObservable j)) g
    let e := (deletionRowOutput (partialTraceRight (T - T')) g).trace
    let r := (deletionRowOutput (partialTraceRight T) g).trace.re
    let r' := (deletionRowOutput (partialTraceRight T') g).trace.re
    let r₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
    let w := checkerboardExteriorBornWeight c x H U h ((gaussianGraphSplit G D p x z).1)
    let P (q : Fin o → Direction D) := FrontierHaar.bathLift a (numberedObservable q)
    let f (W : unitaryGroup (Fin k) ℂ) :=
      w * ∑ q, (e * conj (checkerboardRootHaarReadout X (P q) W) * checkerboardRootHaarReadout Y (P q) W).re / (r * r₀ * r')
    Integrable f (unitaryHaar (Fin k)) ∧ (∫ W, f W ∂unitaryHaar (Fin k)) =
      w * (((a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / ((k : ℝ) ^ 2 - 1)) *
        (e * (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace).re) / (r * r₀ * r') := by
  intro d o a k A B T T' T₀ g g₀ X Y e r r' r₀ w P f
  have hT : T.PosSemidef := ((d.cutState_posSemidef B U).submatrix _).partialTraceRight
  have hT' : T'.PosSemidef := ((d.cutState_posSemidef B U').submatrix _).partialTraceRight
  have hRoot := checkerboardRootHaar_rectangular_signed_sum ho hk g g₀ T T' T₀ hT hT'
    (indexedObservable j) (indexedObservable_isHermitian j)
  refine ⟨hRoot.1.const_mul w, ?_⟩
  dsimp only [f]
  rw [integral_const_mul, hRoot.2, ← mul_div_assoc]

end ExteriorWeight

end PEPSProofs.ReadoutBorn

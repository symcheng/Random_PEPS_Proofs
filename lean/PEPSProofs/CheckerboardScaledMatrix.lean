import PEPSProofs.CheckerboardScaledProbe
import PEPSProofs.CheckerboardSquareIntegrability

/-! Matrix term of fd:eq:checker6AB under the original graph law.
Use a single root replacement in both traces and every selected coordinate.
The same argument includes an empty spectator set. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (bathChannel gaussianBathRows)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction numberedObservable)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

/-- Average a one-site estimate, allowing the integrands to depend on
the whole exterior. The right hand side is evaluated before resampling. -/
theorem integrate_at (x : V) {f b : gaussianGraphSamples G D p → ℝ}
    (hf : Integrable f (gaussianGraphLaw G D p)) (hb : Integrable b (gaussianGraphLaw G D p))
    (hs : ∀ᵐ z ∂gaussianGraphLaw G D p,
      ∀ y : gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p,
        (∀ u, y u x = u) → (∀ u v, v ≠ x → y u v = z v) →
        (∫ u, f (y u) ∂gaussianGraphSiteLaw G D p x) ≤ b z) :
    (∫ z, f z ∂gaussianGraphLaw G D p) ≤ ∫ z, b z ∂gaussianGraphLaw G D p := by
  let e := gaussianGraphSplit G D p x
  let μ := gaussianGraphLaw G D p
  let ν := gaussianGraphSiteLaw G D p x
  let R := fun q : gaussianGraphSamples G D p × gaussianGraphSiteSample G D p x ↦
    e.symm ((e q.1).1, q.2)
  have he := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) x
  have hr : MeasurePreserving R (μ.prod ν) μ :=
    (he.symm e).comp ((measurePreserving_fst.comp he).prod (MeasurePreserving.id ν))
  have hR := hr.integrable_comp_of_integrable hf
  have hm : Integrable f ((μ.prod ν).map R) := hr.map_eq.symm ▸ hf
  have hi := integral_map hr.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hr.map_eq] at hi
  refine hi.trans_le ?_
  refine (integral_prod _ hR).trans_le ?_
  refine integral_mono_ae hR.integral_prod_left hb ?_
  filter_upwards [hs] with z hz
  exact hz (fun u ↦ R (z, u)) (fun u ↦ splitFreshVertex_symm_root x ((e z).1, u))
    (fun u v hv ↦ splitFreshVertex_symm_off_root x ((e z).1, u) ⟨v, hv⟩)

variable (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

abbrev RowSample (D a : ℕ) :=
  Sample (Fin (a * D ^ (c.profile x).1) × InputsAt c x D)

def RootView (h : H → Fin p) {a : ℕ}
    (g : gaussianGraphSiteSample G D p x → RowSample c x D a) : Prop :=
  ∀ (z : gaussianGraphSamples G D p) (K : ChildState c x D),
    let R := bornDefectRows (gaussianGraphRows z) H h
    let X := checkerboardInsertion c x hx (activeGram R x) K
    let e := ((c.rootSelectedNumberingAt x hx D).prodCongr
      (Equiv.refl (c.OtherSelectedEdge x → Fin D))).trans (c.splitSelectedFrontier x).symm
    X.submatrix e e = (RowsAt c x D : ℝ) • tensorMapId
        (bathChannel (gaussianBathRows (g (z x)))) (checkerboardChildMarginal c x hx K) ∧
    X.trace.re = (RowsAt c x D : ℝ) * gaussianProbeTrace
      (checkerboardRootInputCoefficient c x hx K) (g (z x))

theorem root_view [NeZero D] [NeZero p] (hD : 7 ≤ D)
    (hs : x ∈ c.selectedEndpoints) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G D p)
    (he : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U).trace ≠ 0)
    (hf : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U).trace ≠ 0) :
    let A := gaussianGraphRows z
    let T := rootDensity c x hx (bornDefectRows A H h) U
    let F := rootDensity c x hx A U
    ∃ (a : ℕ) (g : gaussianGraphSiteSample G D p x → RowSample c x D a),
      0 < a ∧ a * D ^ (c.profile x).1 = (if x ∈ H then 1 else p) * RowsAt c x D ∧
      RootView c x hx H h g ∧
      RowBounds D (c.profile x).1 a (p * RowsAt c x D) (gaussianGraphSiteLaw G D p x) g
        (fun u ↦ gaussianProbeTrace T (g u))
        (fun u ↦ gaussianProbeTrace F (checkerboardFullSample c x hx u)) := by
  intro A T F
  by_cases hm : x ∈ H
  · refine ⟨D ^ (c.profile x).2, checkerboardSliceSample c x hx (h ⟨x, hm⟩),
      by positivity, by simp only [hm, ↓reduceIte, one_mul, RowsAt], ?_,
      measured_rows hD c x hs hx _ _ _ U he hf⟩
    exact fun y K ↦ ⟨checkerboardInsertion_eq_sliceSample c x hx H U h hm hu y K,
      checkerboardInsertion_trace_sliceSample c x hx H U h hm hu y K⟩
  refine ⟨p * D ^ (c.profile x).2, checkerboardFullSample c x hx,
    Nat.mul_pos (NeZero.pos p) (pow_pos (NeZero.pos D) _),
    by simp only [hm, ↓reduceIte, RowsAt, mul_assoc], ?_,
    unmeasured_rows hD c x hs hx _ _ U (NeZero.pos _) he hf⟩
  intro y K
  dsimp only
  rw [checkerboard_unmeasuredRoot_gram _ H h x hm]
  exact ⟨checkerboardInsertion_eq_fullSample c x hx U hu y K,
    checkerboardInsertion_trace_fullSample c x hx U hu y K⟩

def childDifference (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  let d := c.fullDeletion x
  let R := bornDefectRows (gaussianGraphRows z) H h
  checkerboardChildMarginal c x hx (d.cutState R U - d.cutState R B)

def matrixInput (h : H → Fin p) (z : gaussianGraphSamples G D p)
    (j : c.OtherSelectedEdge x → Direction D) :=
  readRight (childDifference c x hx H U B h z) (indexedObservable j)

variable {a : ℕ} {g : gaussianGraphSiteSample G D p x → RowSample c x D a}

theorem matrix_coordinate [NeZero D] (h : H → Fin p) (ha : 0 < a)
    (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p) (q : c.ContactCoordinate x D) :
    (checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h).m
      (c.contactCoordinateEquiv x hx q) =
      ((RowsAt c x D : ℝ) : ℂ) * (deletionRowOutput (matrixInput c x hx H U B h z q.2)
        (g (z x)) * FrontierHaar.bathLift a (numberedObservable q.1)).trace := by
  let d := c.fullDeletion x
  let R := bornDefectRows (gaussianGraphRows z) H h
  let K := d.cutState R U - d.cutState R B
  let X := checkerboardInsertion c x hx (activeGram R x) K
  let e := ((c.rootSelectedNumberingAt x hx D).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin D))).trans (c.splitSelectedFrontier x).symm
  change checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) X = _
  rw [checkerboardCoordinate_eq_rectangular c x hx q X]
  change (X.submatrix e e * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  have he : X.submatrix e e = _ := (hv z K).1
  rw [he, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_pairing_eq_rowOutput (Nat.mul_pos ha (pow_pos (NeZero.pos D) _))]
  rfl

/-- All the data held fixed in the site integral, including the
exterior weight for a history that may itself contain x. -/
theorem exterior_fixed [NeZero D] (h : H → Fin p) (y z : gaussianGraphSamples G D p)
    (hy : ∀ v, v ≠ x → y v = z v) :
    let A := gaussianGraphRows y
    let A₀ := gaussianGraphRows z
    bornTiltWeight A H (U \ (c.fullDeletion x).removed) h =
      bornTiltWeight A₀ H (U \ (c.fullDeletion x).removed) h ∧
    rootDensity c x hx A U = rootDensity c x hx A₀ U ∧
    rootDensity c x hx (bornDefectRows A H h) U = rootDensity c x hx (bornDefectRows A₀ H h) U ∧
    childDifference c x hx H U B h y = childDifference c x hx H U B h z := by
  intro A A₀
  have hr (v) (hv : v ≠ x) : A v = A₀ v := by
    funext i j
    simp only [A, A₀, gaussianGraphRows, hy v hv]
  have hd (v) (hv : v ≠ x) : bornDefectRows A H h v = bornDefectRows A₀ H h v := by
    funext i
    simp only [bornDefectRows, hr v hv]
  refine ⟨?_, checkerboardRootInputCoefficient_congr_off_root c x hx _ _ U hr,
    checkerboardRootInputCoefficient_congr_off_root c x hx _ _ U hd, ?_⟩
  · have he : (gaussianGraphSplit G D p x y).1 = (gaussianGraphSplit G D p x z).1 :=
      funext fun v ↦ hy v.val v.property
    simp only [A, A₀, checkerboardExteriorBornWeight_eq c x (NeZero.ne D), he]
  simp only [childDifference, checkerboardChildMarginal_sub]
  exact congrArg₂ (· - ·) (checkerboardChildMarginal_congr_off_root c x hx _ _ U hd)
    (checkerboardChildMarginal_congr_off_root c x hx _ _ B hd)

open scoped Classical in
theorem matrix_input_score [NeZero D] [NeZero p] (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    checkerboardInputScore c x hx H U B true h z =
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
        ∑ j, ‖matrixInput c x hx H U B h z j‖ ^ 2 := by
  simp only [checkerboardInputScore, checkerboardInputEnergy, ↓reduceIte, matrixInput, childDifference]

open scoped Classical in
theorem matrix_numerator [NeZero D] (h : H → Fin p) (ha : 0 < a)
    (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p) :
    (∑ j, Complex.normSq ((checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h).m j)) =
      (RowsAt c x D : ℝ) ^ 2 *
        probeSum D (c.profile x).1 a (matrixInput c x hx H U B h z) (g (z x)) := by
  rw [← (c.contactCoordinateEquiv (D := D) x hx).sum_comp, probeSum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [matrix_coordinate c x hx H U B h ha hv, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]

theorem cancel_rows {d r s : ℝ} (w N : ℝ) (hd : d ≠ 0)
    (hr : 0 ≤ d * r) (hs : 0 ≤ d * s) :
    w / (d * r * (d * s)) * (d ^ 2 * N) = w * (N / |r * s|) := by
  have hp := mul_nonneg hr hs
  rw [mul_mul_mul_comm, ← sq] at hp ⊢
  rw [abs_of_nonneg (nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero hd)),
    div_mul_eq_mul_div, mul_left_comm w,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd), mul_div_assoc]

open scoped Classical in
theorem matrix_at_root [NeZero D] [NeZero p] (hu : x ∈ U) (h : H → Fin p)
    (ha : 0 < a) (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p) :
    let A := gaussianGraphRows z
    let R := bornDefectRows A H h
    let r := gaussianProbeTrace (rootDensity c x hx R U) (g (z x))
    let s := gaussianProbeTrace (rootDensity c x hx A U) (checkerboardFullSample c x hx (z x))
    checkerboardLocalScore D c x hx H U B p cbMatrix h z =
      bornTiltWeight A H (U \ (c.fullDeletion x).removed) h *
        (probeSum D (c.profile x).1 a (matrixInput c x hx H U B h z) (g (z x)) / |r * s|) := by
  intro A R r s
  let d := c.fullDeletion x
  let Z (L : SiteRows G D p) := (checkerboardInsertion c x hx (activeGram L x)
    (d.cutState L U)).trace.re
  have hz (L : SiteRows G D p) : 0 ≤ Z L :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx L U hu).trace_nonneg).1
  have hr : Z R = (RowsAt c x D : ℝ) * r := (hv z (d.cutState R U)).2
  have hs : Z A = (RowsAt c x D : ℝ) * s :=
    checkerboardInsertion_trace_fullSample c x hx U hu z (d.cutState A U)
  have hd : (RowsAt c x D : ℝ) ≠ 0 := by
    have hD := NeZero.pos D
    unfold RowsAt
    positivity
  unfold checkerboardLocalScore cbMatrix
  rw [matrix_numerator c x hx H U B h ha hv]
  change bornTiltWeight A H (U \ d.removed) h / (Z R * Z A) * _ = _
  rw [hr, hs]
  exact cancel_rows _ _ hd (hr ▸ hz R) (hs ▸ hz A)

open scoped Classical in
theorem matrix_fixed [NeZero D] [NeZero p] (hu : x ∈ U) (h : H → Fin p)
    (ha : 0 < a) (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p)
    (y : gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p)
    (hy : ∀ u, y u x = u) (ho : ∀ u v, v ≠ x → y u v = z v) :
    let A := gaussianGraphRows z
    let T := rootDensity c x hx (bornDefectRows A H h) U
    let F := rootDensity c x hx A U
    ∀ u, checkerboardLocalScore D c x hx H U B p cbMatrix h (y u) =
      bornTiltWeight A H (U \ (c.fullDeletion x).removed) h *
        (probeSum D (c.profile x).1 a (matrixInput c x hx H U B h z) (g u) /
          |gaussianProbeTrace T (g u) * gaussianProbeTrace F (checkerboardFullSample c x hx u)|) := by
  intro A T F u
  obtain ⟨hw, hf, ht, he⟩ := exterior_fixed c x hx H U B h (y u) z (ho u)
  have hm : matrixInput c x hx H U B h (y u) = matrixInput c x hx H U B h z := by
    unfold matrixInput
    rw [he]
  rw [matrix_at_root c x hx H U B hu h ha hv (y u), hw, hf, ht, hm, hy]

open scoped Classical in
theorem matrix_site [NeZero D] [NeZero p] (hD : 7 ≤ D) (hs : x ∈ c.selectedEndpoints)
    (hu : x ∈ U) (h : H → Fin p) (z : gaussianGraphSamples G D p)
    (he : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U).trace ≠ 0)
    (hf : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U).trace ≠ 0)
    (y : gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p)
    (hy : ∀ u, y u x = u) (ho : ∀ u v, v ≠ x → y u v = z v) :
    let k := (if x ∈ H then 1 else p) * RowsAt c x D
    (∫ u, checkerboardLocalScore D c x hx H U B p cbMatrix h (y u) ∂gaussianGraphSiteLaw G D p x) ≤
      bornMatrix D (c.profile x).1 k (p * RowsAt c x D) * checkerboardInputScore c x hx H U B true h z := by
  dsimp only
  rw [matrix_input_score]
  obtain ⟨a, g, ha, hk, hv, hb⟩ := root_view c x hx H U hD hs hu h z he hf
  have hm := (hb.matrix (matrixInput c x hx H U B h z)).2
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  simp_rw [matrix_fixed c x hx H U B hu h ha hv z y hy ho]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm hw).trans_eq ?_
  rw [mul_left_comm, hk]

theorem matrix_history [NeZero D] [NeZero p] (hD : 7 ≤ D) (hp : 1 < p)
    (hs : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) :
    let k := (if x ∈ H then 1 else p) * RowsAt c x D
    let μ := gaussianGraphLaw G D p
    (∫ z, checkerboardLocalScore D c x hx H U B p cbMatrix h z ∂μ) ≤
      bornMatrix D (c.profile x).1 k (p * RowsAt c x D) *
        ∫ z, checkerboardInputScore c x hx H U B true h z ∂μ := by
  intro k μ
  rw [← integral_const_mul]
  refine integrate_at x (checkerboard_matrix_integrable (by omega : 4 ≤ D) hp c x hx hs H U B h hu hb)
    ((checkerboard_input_weighted (D := D) hp c x hx H U B true h).1.const_mul _) ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz hr
  exact matrix_site c x hx H U B hD hs hu h z
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ U (hr U) (c.fullDeletion x))
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ U (hz U) (c.fullDeletion x))

/-- The matrix square in fd:eq:checker6AB, on any finite graph. No colour,
degree or spectator hypothesis is needed for this term. -/
theorem matrix_square [NeZero D] (hD : 7 ≤ D) (hp : 1 < p)
    (hs : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (if x ∈ H then 1 else p) * D ^ (o + t)
    let k₀ := p * D ^ (o + t)
    checkerboardLocalMean D c x hx H U B p cbMatrix ≤
      bornMatrix D o k k₀ * checkerboardInputMean D c x hx H U B p true := by
  let : NeZero p := ⟨Nat.ne_of_gt (by omega)⟩
  have hn : D ^ ((c.profile x).1 + (c.profile x).2) = RowsAt c x D := by rw [add_comm, pow_add]
  dsimp only [checkerboardLocalMean, checkerboardInputMean]
  rw [hn, ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun h _ ↦ matrix_history c x hx H U B hD hp hs hu hb h) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardScale

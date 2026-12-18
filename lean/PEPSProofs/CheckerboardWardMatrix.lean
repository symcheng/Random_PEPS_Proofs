import PEPSProofs.CheckerboardWardResample
import PEPSProofs.CheckerboardSignedCavityBridge

/-! Matrix charge at a measured black root with one selected leg
and no bath. The 35 traceless directions give the factor 35/36. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type} {p : ℕ} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Kronecker
open FrontierFive (indexedObservable)
open FrontierTracelessBasis (numberedObservable)
open FrontierParseval (readRight)

def cbWardMatrixRow {D : ℕ} (c : Cut G) (x : V) (q : c.ContactCoordinate x D) :=
  FrontierHaar.bathLift (D ^ (c.profile x).2) (numberedObservable q.1)

def cbWardDelta {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  let d := c.fullDeletion x
  let A := bornDefectRows (gaussianGraphRows z) H h
  checkerboardChildMarginal c x hx (d.cutState A U - d.cutState A B)

def cbWardMatrixInput (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p) (q : c.ContactCoordinate x 6) :=
  readRight (cbWardDelta c x hx H U B h z) (indexedObservable q.2)

theorem cbWard_delta_replace (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p) (a : gaussianGraphSiteSample G 6 p x) :
    cbWardDelta c x hx H U B h (cbWardReplace x z a) = cbWardDelta c x hx H U B h z := by
  simp only [cbWardDelta, checkerboardChildMarginal_sub,
    checkerboardChildMarginal_congr_off_root c x hx _ _ U (cbWard_replace_defect x H h z a),
    checkerboardChildMarginal_congr_off_root c x hx _ _ B (cbWard_replace_defect x H h z a)]

theorem cbWard_matrix_traceless (c : Cut G) (x : V) (ho : (c.profile x).1 = 1)
    (q : c.ContactCoordinate x 6) : (cbWardMatrixRow c x q).trace = 0 := by
  rw [cbWardMatrixRow, FrontierHaar.bathLift_trace,
    FrontierTracelessBasis.numberedObservable_trace (by omega : 0 < (c.profile x).1), mul_zero]

open scoped Classical in
theorem cbWard_matrix_size (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (H U B : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    (36 / 35 * bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h) *
      (∑ q, ‖cbWardMatrixRow c x q‖ ^ 2 * ‖cbWardMatrixInput c x hx H U B h z q‖ ^ 2 / 36) =
        checkerboardInputScore c x hx H U B true h z := by
  have hn (q : c.ContactCoordinate x 6) : ‖cbWardMatrixRow c x q‖ ^ 2 = 1 := by
    rw [cbWardMatrixRow, FrontierHaar.bathLift_frobenius_sq,
      FrontierTracelessBasis.numberedObservable_frobenius_sq, mul_one]
    simp [ht]
  simp only [hn, one_mul, Fintype.sum_prod_type, cbWardMatrixInput, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, FrontierTracelessBasis.card_product_directions, ho]
  simp only [checkerboardInputScore, checkerboardInputEnergy, ite_true, cbWardDelta]
  norm_num
  ring

theorem cbWard_matrix_coordinate [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (q : c.ContactCoordinate x 6) :
    (checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h).m
      (c.contactCoordinateEquiv x hx q) =
      ((cbWardRows c x : ℝ) : ℂ) * (deletionRowOutput (cbWardMatrixInput c x hx H U B h z q)
        (checkerboardSliceSample c x hx (h ⟨x, hm⟩) (z x)) * cbWardMatrixRow c x q).trace := by
  let d := c.fullDeletion x
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := d.cutState A U - d.cutState A B
  let X := checkerboardInsertion c x hx (activeGram A x)
  let e := ((c.rootSelectedNumberingAt x hx 6).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin 6))).trans (c.splitSelectedFrontier x).symm
  change checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) (X K) = _
  rw [checkerboardCoordinate_eq_rectangular c x hx q (X K)]
  change (((X K).submatrix e e) * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  have he : (X K).submatrix e e = _ := checkerboardInsertion_eq_sliceSample c x hx H U h hm hu z K
  rw [he, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_pairing_eq_rowOutput (by positivity)]
  rfl

open scoped Classical in
theorem cbWard_matrix_sum [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (a : gaussianGraphSiteSample G 6 p x) :
    (∑ j, Complex.normSq ((checkerboardLocalSquares c x hx
      (gaussianGraphRows (cbWardReplace x z a)) H U B h).m j)) =
    (cbWardRows c x : ℝ) ^ 2 * ∑ q,
      Complex.normSq (deletionRowOutput (cbWardMatrixInput c x hx H U B h z q)
        (checkerboardSliceSample c x hx (h ⟨x, hm⟩) a) * cbWardMatrixRow c x q).trace := by
  rw [← (c.contactCoordinateEquiv (D := 6) x hx).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cbWard_matrix_coordinate c x hx H U B hm hu, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, cbWard_replace_root, cbWardMatrixInput, cbWard_delta_replace]
  rfl

theorem cbWard_matrix_at_root (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h : H → Fin p) :
    cbWardAtRoot c x hx H U B hm true hθ h
      (fun z ↦ 36 / 35 * cbWardMixedScore c x hx H U B true θ h z) := by
  classical
  let : NeZero p := ⟨by omega⟩
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  have he := (cbWard_replace_preserving G x p).quasiMeasurePreserving.ae
    (cbWard_mixed_score_eq_rows hp c x hx H U B hu true θ h)
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h, Measure.ae_ae_of_ae_prod he] with z hd hz
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  refine cbWard_root_square hp c x hx H U B hm hu hk true hθ h
    (fun y ↦ 36 / 35 * cbWardMixedScore c x hx H U B true θ h y) z hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 35) hw) (cbWardMatrixRow c x)
    (cbWardMatrixInput c x hx H U B h z) (cbWard_matrix_traceless c x ho)
    (cbWard_matrix_size c x hx ho ht H U B h z).le ?_
  filter_upwards [hz] with a ha
  simp only [↓reduceIte] at ha
  rw [ha, cbWard_matrix_sum c x hx H U B hm hu h z a, cbWard_replace_born, cbWardDenom,
    ← mul_assoc, ← mul_div_assoc]

theorem cbWard_matrix_score (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (θ : ℝ) (h : H → Fin p) :
    Measurable (cbWardMixedScore c x hx H U B true θ h) ∧
      ∀ z, 0 ≤ cbWardMixedScore c x hx H U B true θ h z := by
  have ha : Measurable (cbWardTrace (D := 6) c x hx H U h) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := 6) c x hx H U h hu))
  have ha' : Measurable (cbWardReference (D := 6) (p := p) c x hx U) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_checkerboardInserted (D := 6) (p := p) c x hx U hu))
  constructor
  · exact ((ha.mul ha').div (((measurable_const.mul ha).add (measurable_const.mul ha')).pow_const 2)).mul
      (cbWard_score_integrable_rows hp c x hx hsel H U B hu hb true h).2
  intro z
  have ht (R : SiteRows G 6 p) :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx R U hu).trace_nonneg).1
  exact mul_nonneg (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _))
    (mul_nonneg (checkerboard_squares_weight c x hx (gaussianGraphRows z) H U B h hu)
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))

theorem cbWard_matrix_reduction (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B) :
    CheckerboardWardProbeReduction c x hx H U B hm true 1 p := by
  refine cbWard_from_root hp c x hx H U B hm true 1
    (fun θ h z ↦ 36 / 35 * cbWardMixedScore c x hx H U B true θ h z) ?_
    (fun _ hθ h ↦ cbWard_matrix_at_root hp c x hx ho ht H U B hm hu hθ h) ?_
  · intro θ h
    obtain ⟨hi, hn⟩ := cbWard_matrix_score hp c x hx hsel H U B hu hb θ h
    exact ⟨measurable_const.mul hi, fun z ↦ mul_nonneg (by norm_num) (hn z)⟩
  intro θ _ _
  simp only [cbWardMass, integral_const_mul, ← Finset.mul_sum, cbWardRow, ↓reduceIte]
  apply le_of_eq
  ring

end PEPSProofs.ReadoutBorn

import PEPSProofs.CheckerboardDeletionRectangular
import PEPSProofs.CheckerboardSpectatorBound

/-! The mixed signed summand of graph deletion in the normalized Gaussian
root and spectator coordinates. -/

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (bathChannel gaussianBathRows trace_tensorMapId_observable
  trace_tensorMapId_eq_partialTrace trace_gaussianBathRows_pairing)
open FrontierParseval (readRight)
open FrontierTracelessBasis (numberedObservable)

section Rectangular

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

omit [DecidableEq I] [DecidableEq R] in
/-- The coefficient of a root probe and a spectator probe is the lifted
root pairing on the spectator coefficient of the incoming matrix. -/
theorem checkerboardBath_pairing_eq_rowOutput {a b : ℕ} (hk : 0 < a * b)
    (g : Sample (Fin (a * b) × I)) (T : Matrix (I × R) (I × R) ℂ)
    (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ) :
    (tensorMapId (bathChannel (gaussianBathRows g)) T * (H ⊗ₖ F)).trace =
      (deletionRowOutput (readRight T F) g * FrontierHaar.bathLift a H).trace := by
  rw [trace_tensorMapId_observable, trace_gaussianBathRows_pairing hk]

omit [DecidableEq I] in
/-- The complex scalar readout, including that on a signed difference, uses
only the fresh marginal of the incoming matrix. -/
theorem checkerboardBath_trace_eq_rowOutput {a b : ℕ} (hk : 0 < a * b)
    (g : Sample (Fin (a * b) × I)) (T : Matrix (I × R) (I × R) ℂ) :
    (tensorMapId (bathChannel (gaussianBathRows g)) T).trace =
      (deletionRowOutput (partialTraceRight T) g).trace := by
  rw [trace_tensorMapId_eq_partialTrace,
    ← Matrix.mul_one (bathChannel (gaussianBathRows g) (partialTraceRight T)),
    trace_gaussianBathRows_pairing hk]
  have hLift : FrontierHaar.bathLift a (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
    rw [FrontierHaar.bathLift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [hLift, Matrix.mul_one]

/-- The received root rows, spectator coefficient and normalization
readouts in the signed mixed cubic. Both root readouts are supplied by the
caller so the traced and projected channels can use the same Gaussian draw. -/
def checkerboardRectangularSignedTerm {a a₀ b : ℕ}
    (g : Sample (Fin (a * b) × I)) (g₀ : Sample (Fin (a₀ * b) × I))
    (T T' T₀ : Matrix (I × R) (I × R) ℂ) (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ) : ℝ :=
  let d := (deletionRowOutput (partialTraceRight (T - T')) g).trace
  let m := (deletionRowOutput (readRight (T - T') F) g * FrontierHaar.bathLift a H).trace
  let b' := (deletionRowOutput (readRight T' F) g * FrontierHaar.bathLift a H).trace
  let z := (deletionRowOutput (partialTraceRight T) g).trace.re
  let z' := (deletionRowOutput (partialTraceRight T') g).trace.re
  let z₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
  (d * conj m * b').re / (z * z₀ * z')

private theorem checkerboardSignedCubic_scale (r : ℝ) (hr : r ≠ 0)
    (d m b' : ℂ) (z z₀ z' : ℝ) :
    (((r : ℂ) * d) * conj ((r : ℂ) * m) * ((r : ℂ) * b')).re /
      ((r * z) * (r * z₀) * (r * z')) = (d * conj m * b').re / (z * z₀ * z') := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show ((r : ℂ) * d) * ((r : ℂ) * conj m) * ((r : ℂ) * b') =
    ((r ^ 3 : ℝ) : ℂ) * (d * conj m * b') by push_cast; ring, Complex.re_ofReal_mul]
  rw [show r * z * (r * z₀) * (r * z') = r ^ 3 * (z * z₀ * z') by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr)

/-- The cross term subtracted from the two nonnegative squares in the
normalized graph deletion identity. -/
theorem checkerboardSignedCubic_sq_sub (d m b' : ℂ) (z' : ℝ) :
    Complex.normSq (m - d * ((z' : ℂ)⁻¹ * b')) =
      Complex.normSq m + Complex.normSq (d * ((z' : ℂ)⁻¹ * b')) -
        2 * ((d * conj m * b').re / z') := by
  let q := d * ((z' : ℂ)⁻¹ * b')
  change Complex.normSq (m - q) = Complex.normSq m + Complex.normSq q - 2 * ((d * conj m * b').re / z')
  rw [sub_eq_add_neg, Complex.normSq_add]
  simp only [map_neg, mul_neg, Complex.neg_re, Complex.normSq_neg]
  have hre : (m * conj q).re = (conj m * q).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  have hq : conj m * q = ((z'⁻¹ : ℝ) : ℂ) * (d * conj m * b') := by
    dsimp only [q]
    push_cast
    ring
  rw [hq, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm z'⁻¹]
  ring

omit [DecidableEq I] in
/-- The normalized scalar in the signed cubic is the original Gaussian
quadratic probe of the transposed retained marginal. -/
theorem checkerboardBath_readout_eq_gaussianProbeTrace {a b : ℕ} (hk : 0 < a * b)
    (g : Sample (Fin (a * b) × I)) (T : Matrix (I × R) (I × R) ℂ) :
    (deletionRowOutput (partialTraceRight T) g).trace.re = gaussianProbeTrace (partialTraceRight T)ᵀ g := by
  rw [← checkerboardBath_trace_eq_rowOutput hk g T, FrontierFive.Cut.trace_gaussianBathRows_tensorMap hk]

end Rectangular

section Graph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev Fresh (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev Spectator (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev ChildMatrix (c : Cut G) (x : V) (D : ℕ) :=
  Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ
private abbrev ParentMatrix (c : Cut G) (D : ℕ) :=
  Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ

/-- One signed cross summand of the squared deletion identity, prior to
multiplication by the exterior Born weight. -/
def checkerboardGraphSignedTerm (c : Cut G) (x : V)
    (X X₀ : ChildMatrix c x D →ₗ[ℂ] ParentMatrix c D)
    (K K' K₀ : ChildMatrix c x D) (j : c.SelectedEdge → FrontierTracelessBasis.Direction D) : ℝ :=
  let δ := X (K - K')
  let Z' := X K'
  (δ.trace * conj (checkerboardCoordinate c j δ) * checkerboardCoordinate c j Z').re /
    ((X K).trace.re * (X₀ K₀).trace.re * Z'.trace.re)

set_option maxHeartbeats 900000 in
private theorem checkerboardGraphSignedTerm_eq_rectangular_of_reindex
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (X X₀ : ChildMatrix c x D →ₗ[ℂ] ParentMatrix c D)
    (K K' K₀ : ChildMatrix c x D) (q : c.ContactCoordinate x D)
    {a a₀ : ℕ} (ha : 0 < a * D ^ (c.profile x).1) (ha₀ : 0 < a₀ * D ^ (c.profile x).1)
    (g : Sample (Fin (a * D ^ (c.profile x).1) × Fresh c x D))
    (g₀ : Sample (Fin (a₀ * D ^ (c.profile x).1) × Fresh c x D))
    (r : ℝ) (hr : r ≠ 0)
    (hX : let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (Spectator c x D))
      let e := e.trans (c.splitSelectedFrontier x).symm
      ∀ L, (X L).submatrix e e = r • tensorMapId (bathChannel (gaussianBathRows g))
        (checkerboardChildMarginal c x hx L))
    (hX₀ : let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (Spectator c x D))
      let e := e.trans (c.splitSelectedFrontier x).symm
      ∀ L, (X₀ L).submatrix e e = r • tensorMapId (bathChannel (gaussianBathRows g₀))
        (checkerboardChildMarginal c x hx L)) :
    checkerboardGraphSignedTerm c x X X₀ K K' K₀ (c.contactCoordinateEquiv x hx q) =
      checkerboardRectangularSignedTerm g g₀ (checkerboardChildMarginal c x hx K)
        (checkerboardChildMarginal c x hx K') (checkerboardChildMarginal c x hx K₀)
        (numberedObservable q.1) (indexedObservable q.2) := by
  classical
  let e := ((c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (Spectator c x D))).trans
    (c.splitSelectedFrontier x).symm
  let P := checkerboardChildMarginal (D := D) c x hx
  let j := c.contactCoordinateEquiv x hx q
  let H := numberedObservable q.1
  let F := indexedObservable q.2
  have hTrace {n : ℕ} (hn : 0 < n * D ^ (c.profile x).1)
      (u : Sample (Fin (n * D ^ (c.profile x).1) × Fresh c x D))
      (Y : ChildMatrix c x D →ₗ[ℂ] ParentMatrix c D)
      (hY : ∀ L, (Y L).submatrix e e = r • tensorMapId (bathChannel (gaussianBathRows u)) (P L))
      (L : ChildMatrix c x D) :
      (Y L).trace = (r : ℂ) * (deletionRowOutput (partialTraceRight (P L)) u).trace := by
    rw [← Matrix.trace_submatrix_equiv e, hY L, Matrix.trace_smul, Complex.real_smul,
      checkerboardBath_trace_eq_rowOutput hn]
  have hCoord (L : ChildMatrix c x D) : checkerboardCoordinate c j (X L) =
      (r : ℂ) * (deletionRowOutput (readRight (P L) F) g * FrontierHaar.bathLift a H).trace := by
    rw [checkerboardCoordinate_eq_rectangular c x hx q (X L)]
    change (((X L).submatrix e e) * (H ⊗ₖ F)).trace = _
    rw [hX L, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, checkerboardBath_pairing_eq_rowOutput ha]
  dsimp only [checkerboardGraphSignedTerm, checkerboardRectangularSignedTerm]
  rw [hTrace ha g X hX (K - K'), hCoord (K - K'), hCoord K', hTrace ha g X hX K,
    hTrace ha₀ g₀ X₀ hX₀ K₀, hTrace ha g X hX K']
  simp only [P, checkerboardChildMarginal_sub, Complex.re_ofReal_mul]
  apply checkerboardSignedCubic_scale r hr

set_option maxHeartbeats 1000000 in
/-- At a projected root, the signed mixed term uses the indicated physical
slice for the target and reference, and the entire same tensor for the baseline. -/
theorem checkerboardGraphSignedTerm_eq_sliceSample [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p)
    (K K' K₀ : ChildMatrix c x D) (q : c.ContactCoordinate x D) :
    let A := gaussianGraphRows z
    let X := checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x)
    let X₀ := checkerboardInsertion c x hx (activeGram A x)
    checkerboardGraphSignedTerm c x X X₀ K K' K₀ (c.contactCoordinateEquiv x hx q) =
      checkerboardRectangularSignedTerm
        (checkerboardSliceSample c x hx (h ⟨x, hxH⟩) (z x)) (checkerboardFullSample c x hx (z x))
        (checkerboardChildMarginal c x hx K) (checkerboardChildMarginal c x hx K')
        (checkerboardChildMarginal c x hx K₀) (numberedObservable q.1) (indexedObservable q.2) := by
  intro A X X₀
  let a := D ^ (c.profile x).2
  let b := D ^ (c.profile x).1
  have hD : 0 < D := NeZero.pos D
  have hp : 0 < p := NeZero.pos p
  have ha : 0 < a * b := by dsimp [a, b]; positivity
  have ha₀ : 0 < (p * a) * b := Nat.mul_pos (Nat.mul_pos hp (pow_pos hD _)) (pow_pos hD _)
  have hr : ((a * b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha : 0 < ((a * b : ℕ) : ℝ)).ne'
  exact checkerboardGraphSignedTerm_eq_rectangular_of_reindex c x hx X X₀ K K' K₀ q ha ha₀ _ _ _ hr
    (checkerboardInsertion_eq_sliceSample c x hx H U h hxH hxU z)
    (checkerboardInsertion_eq_fullSample c x hx U hxU z)

set_option maxHeartbeats 1000000 in
/-- At an ordinary root both normalized channels use the full original
root sample; spectator inputs and the three normalizers retain their own matrices. -/
theorem checkerboardGraphSignedTerm_eq_fullSample [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (h : H → Fin p)
    (hxH : x ∉ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p)
    (K K' K₀ : ChildMatrix c x D) (q : c.ContactCoordinate x D) :
    let A := gaussianGraphRows z
    let X := checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x)
    let X₀ := checkerboardInsertion c x hx (activeGram A x)
    checkerboardGraphSignedTerm c x X X₀ K K' K₀ (c.contactCoordinateEquiv x hx q) =
      checkerboardRectangularSignedTerm (checkerboardFullSample c x hx (z x))
        (checkerboardFullSample c x hx (z x))
        (checkerboardChildMarginal c x hx K) (checkerboardChildMarginal c x hx K')
        (checkerboardChildMarginal c x hx K₀) (numberedObservable q.1) (indexedObservable q.2) := by
  intro A X X₀
  let a := D ^ (c.profile x).2
  let b := D ^ (c.profile x).1
  have hD : 0 < D := NeZero.pos D
  have hp : 0 < p := NeZero.pos p
  have ha : 0 < a * b := by dsimp [a, b]; positivity
  have ha₀ : 0 < (p * a) * b := Nat.mul_pos (Nat.mul_pos hp (pow_pos hD _)) (pow_pos hD _)
  have hr : ((a * b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha : 0 < ((a * b : ℕ) : ℝ)).ne'
  have hXX₀ : X = X₀ := by
    simp only [X, X₀, checkerboard_unmeasuredRoot_gram A H h x hxH]
  rw [hXX₀]
  exact checkerboardGraphSignedTerm_eq_rectangular_of_reindex c x hx X₀ X₀ K K' K₀ q ha₀ ha₀ _ _ _ hr
    (checkerboardInsertion_eq_fullSample c x hx U hxU z)
    (checkerboardInsertion_eq_fullSample c x hx U hxU z)

/-- The three incoming matrices are actual positive child states and have
unit trace whenever the child contraction is nonzero. -/
theorem checkerboardChildMarginal_density (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V)
    (hU : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let T := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U)
    T.PosSemidef ∧ T.trace = 1 := by
  intro T
  let d := c.fullDeletion x
  let e := (c.childMarginalIndex (D := D) x).trans (c.splitChildBoundary d x hx rfl).symm
  change (partialTraceRight ((d.cutState A U).submatrix e e)).PosSemidef ∧ _
  refine ⟨((d.cutState_posSemidef A U).submatrix e).partialTraceRight, ?_⟩
  change (partialTraceRight ((d.cutState A U).submatrix e e)).trace = 1
  rw [trace_partialTraceRight, trace_submatrix_equiv, d.cutState_trace A U hU]

/-- The measured root slice is a row block of an exact relabeling of the
whole same root sample, uniformly for every physical outcome and draw. -/
theorem checkerboardRoot_fullSlice_coupled (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ∃ e : (Fin ((p * D ^ (c.profile x).2) * D ^ (c.profile x).1) × Fresh c x D) ≃
      (Fin p × (Fin (D ^ (c.profile x).2 * D ^ (c.profile x).1) × Fresh c x D)),
      ∀ (z : gaussianGraphSiteSample G D p x) (s : Fin p),
        checkerboardSliceSample c x hx s z =
          closedRowBlock s (reindexSample e (checkerboardFullSample c x hx z)) := by
  refine ⟨?_, ?_⟩
  swap
  intro z s
  unfold checkerboardSliceSample
  rfl

/-- Before tracing the physical spectator labels, use the actual child
augmented state, keeping the fresh input and selected old virtual labels. -/
def checkerboardChildAugmentedMarginal (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U S : Finset V) :
    Matrix ((Fresh c x D × Spectator c x D) × (c.fullDeletion x).AugmentedRows S p)
      ((Fresh c x D × Spectator c x D) × (c.fullDeletion x).AugmentedRows S p) ℂ :=
  let d := c.fullDeletion x
  let e := (c.childMarginalIndex (D := D) x).trans (c.splitChildBoundary d x hx rfl).symm
  let e' (q : ((Fresh c x D × Spectator c x D) × d.AugmentedRows S p) × (c.OtherTracedEdge x → Fin D)) :=
    (e (q.1.1, q.2), q.1.2)
  partialTraceRight ((d.augmentedState A U S).submatrix e' e')

/-- Removing the additional physical spectator register recovers precisely
the normalized matrix used in the signed rectangular identity. -/
theorem checkerboardChildAugmentedMarginal_trace_physical (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U S : Finset V) (hS : S ⊆ U) :
    partialTraceRight (checkerboardChildAugmentedMarginal c x hx A U S) =
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U) := by
  classical
  let d := c.fullDeletion x
  rw [← d.partialTrace_augmentedState A U S hS]
  apply Matrix.ext
  intro i j
  simp only [checkerboardChildAugmentedMarginal, checkerboardChildMarginal, partialTraceRight_apply,
    Matrix.submatrix_apply]
  exact Finset.sum_comm

/-- The incoming augmented matrix for the spectator calculation is a
positive trace-one reduction of the actual child boundary state. -/
theorem checkerboardChildAugmentedMarginal_density (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U S : Finset V) (hS : S ⊆ U)
    (hU : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let T := checkerboardChildAugmentedMarginal c x hx A U S
    T.PosSemidef ∧ T.trace = 1 := by
  intro T
  refine ⟨?_, ?_⟩
  · dsimp only [T, checkerboardChildAugmentedMarginal]
    exact (((c.fullDeletion x).augmentedState_posSemidef A U S).submatrix _).partialTraceRight
  · rw [← trace_partialTraceRight, checkerboardChildAugmentedMarginal_trace_physical c x hx A U S hS]
    exact (checkerboardChildMarginal_density c x hx A U hU).2

end Graph

/-- The coefficient used in the product Haar estimate is exactly the
spectator trace coordinate used by the rectangular root output. -/
theorem checkerboardSpectatorCoefficient_eq_readRight {I : Type*} {D : ℕ}
    (es : List (FrontierHaar.Endpoint D))
    (B : Matrix (I × FrontierHaar.BoundaryIndex es) (I × FrontierHaar.BoundaryIndex es) ℂ)
    (U : FrontierHaar.BoundarySample es) (j : FrontierHaar.BoundaryDirection es) :
    checkerboardSpectatorCoefficient es B U j = readRight B (FrontierHaar.boundaryRotatedObservable es U j) := rfl

end PEPSProofs.ReadoutBorn

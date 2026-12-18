import PEPSProofs.DenseBathSampling
import PEPSProofs.ReadoutBasis
import QICLean.Algebra.UnitaryMulVecInner

/-! The dense sampler in arbitrary fixed orthonormal measurement bases. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped BigOperators ComplexConjugate ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass transcript transcript_nonneg)
open TorusArithmetic (dot run_dot materialize run_materialize)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

private abbrev BasisEntry (L D p : ℕ) [NeZero L] [Fact (1 < L)] :=
  (v : TorusVertex L L) × (Fin p × SiteIndex (torusGraph L L) D v)

/-- Compute and store each transformed physical row once. -/
def denseBathBasisRowsArithmetic (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ)
    (A : SquareTorusRows L D p) : Arithmetic (SquareTorusRows L D p) := do
  let entries ← materialize (fun x : BasisEntry L D p ↦
    dot (fun b ↦ (W x.1 : Matrix (Fin p) (Fin p) ℂ) x.2.1 b) (fun b ↦ A x.1 b x.2.2))
  pure fun v a i ↦ entries ⟨v, a, i⟩

/-- Two scalar operations per term, `p` terms per stored entry. -/
def denseBathBasisRowsCount (L D p : ℕ) : ℕ := 2 * (L * L) * p ^ 2 * D ^ 4

omit [NeZero p] in
theorem run_denseBathBasisRowsArithmetic (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ)
    (A : SquareTorusRows L D p) :
    (denseBathBasisRowsArithmetic W A).run =
      (basisRows W A, Multiplicative.ofAdd (denseBathBasisRowsCount L D p)) := by
  have hentry (x : BasisEntry L D p) :
      (dot (fun b ↦ (W x.1 : Matrix (Fin p) (Fin p) ℂ) x.2.1 b) (fun b ↦ A x.1 b x.2.2)).run =
        (basisRows W A x.1 x.2.1 x.2.2, Multiplicative.ofAdd (2 * p)) := run_dot _ _
  have hcard (v : TorusVertex L L) : Fintype.card (SiteIndex (torusGraph L L) D v) = D ^ 4 := by
    let e : SiteIndex (torusGraph L L) D v ≃ (Fin 4 → Fin D) :=
      (torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl (Fin D))
    simpa using Fintype.card_congr e
  rw [denseBathBasisRowsArithmetic, run_bind, run_materialize _ _ hentry, run_pure]
  refine Prod.ext (by rfl) ?_
  simp only [BasisEntry, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hcard,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TorusVertex, ZMod.card]
  change (L * L * (p * D ^ 4)) * (2 * p) + 0 = denseBathBasisRowsCount L D p
  unfold denseBathBasisRowsCount
  ring

/-- The counted run takes the one-time change of physical basis and then
performs the same categorical draws on the stored rows. -/
def countedDenseBathTranscriptInBasis {k : ℕ} (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ)
    (A : SquareTorusRows L D p) (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r)
    (u : Fin k → unitInterval) : Arithmetic (Fin k → Fin p) := do
  let B ← denseBathBasisRowsArithmetic W A
  countedDenseBathTranscript B e hr u

theorem run_countedDenseBathTranscriptInBasis {k : ℕ} (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ)
    (A : SquareTorusRows L D p) (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r)
    (u : Fin k → unitInterval) :
    (countedDenseBathTranscriptInBasis W A e hr u).run =
      ((countedDenseBathTranscript (basisRows W A) e hr u).run.1,
        Multiplicative.ofAdd (denseBathBasisRowsCount L D p) *
          (countedDenseBathTranscript (basisRows W A) e hr u).run.2) := by
  rw [countedDenseBathTranscriptInBasis, run_bind, run_denseBathBasisRowsArithmetic]

theorem countedDenseBathTranscriptInBasis_cost {k : ℕ}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hD : 2 ≤ D) {r : ℕ} (hr : 0 < r)
    (u : Fin k → unitInterval) :
    (countedDenseBathTranscriptInBasis W A e hr u).run.2.toAdd ≤ denseBathBasisRowsCount L D p +
      k * p * ((6 * p + 27) * (L * L) * D ^ (32 * r + 32) + 4) := by
  rw [run_countedDenseBathTranscriptInBasis]
  exact Nat.add_le_add_left (countedDenseBathTranscript_cost (basisRows W A) e hD hr u) _

/-- Mass of an actual categorical output after rotating a fixed input. -/
def countedDenseBathTranscriptMassInBasis {k : ℕ}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) (h : Fin k → Fin p) : ℝ :=
  (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval)).real
    {u | (countedDenseBathTranscriptInBasis W A e hr u).run.1 = h}

theorem countedDenseBathTranscriptMassInBasis_eq {k : ℕ}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hD : 0 < D) {r : ℕ} (hr : 0 < r)
    (hA : ∀ H y U, 0 < partialContraction (bornDefectRows (basisRows W A) H y) U) :
    countedDenseBathTranscriptMassInBasis W A e hr =
      transcript (fun n g ↦ normalizedMass (denseBathOrderedWeight (basisRows W A) e r n g)) k := by
  funext h
  rw [countedDenseBathTranscriptMassInBasis, measureReal_def]
  simp only [run_countedDenseBathTranscriptInBasis]
  rw [countedDenseBathTranscript_law (basisRows W A) e hD hr hA]
  exact ENNReal.toReal_ofReal (transcript_nonneg _
    (fun n g a ↦ (SequentialSampling.normalizedMass_pos _
      (denseBathOrderedWeight_pos (basisRows W A) e r hD hA n g) a).le) k h)

/-- The computational-basis failure probability at the given radius. -/
def DenseBathComputationalSamplingBound {k : ℕ} (e : Fin k ↪ TorusVertex L L) (r : ℕ)
    (ε η : ℝ) : Prop :=
  (gaussianGraphLaw (torusGraph L L) D p).real {z |
    ε < finiteTV (sharpOrderedHistoryMass (gaussianGraphRows z) e)
      (transcript (fun n g ↦ normalizedMass (denseBathOrderedWeight (gaussianGraphRows z) e r n g)) k)} ≤ η

omit [Fact (2 < L)] [NeZero p] in
private theorem denseBath_basisRows_measureReal {E : SquareTorusRows L D p → Prop}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) :
    (gaussianGraphLaw (torusGraph L L) D p).real {z | E (basisRows W (gaussianGraphRows z))} =
      (gaussianGraphLaw (torusGraph L L) D p).real {z | E (gaussianGraphRows z)} := by
  simp_rw [← gaussianGraphRows_basisSample W]
  exact congrArg ENNReal.toReal
    ((basisSample_measurePreserving (G := torusGraph L L) (D := D) W).measure_preimage_emb
      (basisSample (G := torusGraph L L) (D := D) W).measurableEmbedding {z | E (gaussianGraphRows z)})

/-- Transfer the computational-basis guarantee to the actual sampler
in any fixed unitary coordinates on the original Gaussian input. -/
theorem countedDenseBathSampler_basis_transfer {k : ℕ}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (e : Fin k ↪ TorusVertex L L)
    (hD : 2 ≤ D) {r : ℕ} (hr : 0 < r) {ε η : ℝ}
    (hComputational : DenseBathComputationalSamplingBound (D := D) (p := p) e r ε η) :
    (∀ (A : SquareTorusRows L D p) (u : Fin k → unitInterval),
      (countedDenseBathTranscriptInBasis W A e hr u).run.2.toAdd ≤ denseBathBasisRowsCount L D p +
        k * p * ((6 * p + 27) * (L * L) * D ^ (32 * r + 32) + 4)) ∧
    (gaussianGraphLaw (torusGraph L L) D p).real {z |
      ε < finiteTV (sharpOrderedHistoryMass (basisRows W (gaussianGraphRows z)) e)
        (countedDenseBathTranscriptMassInBasis W (gaussianGraphRows z) e hr)} ≤ η := by
  refine ⟨fun A u ↦ countedDenseBathTranscriptInBasis_cost W A e hD hr u, ?_⟩
  let μ := gaussianGraphLaw (torusGraph L L) D p
  let E (A : SquareTorusRows L D p) :=
    ε < finiteTV (sharpOrderedHistoryMass A e)
      (transcript (fun n g ↦ normalizedMass (denseBathOrderedWeight A e r n g)) k)
  have hD₀ : 0 < D := by omega
  have hAll : ∀ᵐ z ∂μ, ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD₀.ne' (NeZero.ne p) H y
  have hRotated : ∀ᵐ z ∂μ, ∀ H y U,
      0 < partialContraction (bornDefectRows (basisRows W (gaussianGraphRows z)) H y) U := by
    simp_rw [← gaussianGraphRows_basisSample W]
    exact (basisSample_measurePreserving (G := torusGraph L L) (D := D) W).quasiMeasurePreserving.ae hAll
  have hSame : {z | ε < finiteTV (sharpOrderedHistoryMass (basisRows W (gaussianGraphRows z)) e)
      (countedDenseBathTranscriptMassInBasis W (gaussianGraphRows z) e hr)} =ᵐ[μ]
      {z | E (basisRows W (gaussianGraphRows z))} := by
    filter_upwards [hRotated] with z hz
    simp only [countedDenseBathTranscriptMassInBasis_eq W _ e hD₀ hr hz, E]
  rw [measureReal_def, measure_congr hSame, ← measureReal_def, denseBath_basisRows_measureReal W]
  exact hComputational

/-- The unitary matrix of measurement coordinates. Its rows are the
conjugates of the prescribed orthonormal basis vectors. -/
def denseBathBasisUnitary (b : OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))) :
    Matrix.unitaryGroup (Fin p) ℂ :=
  ⟨b.toBasis.toMatrix (EuclideanSpace.basisFun (Fin p) ℂ),
    Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose]
      exact OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self b
        (EuclideanSpace.basisFun (Fin p) ℂ))⟩

omit [NeZero p] in
theorem denseBathBasisUnitary_apply (b : OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (a s : Fin p) :
    (denseBathBasisUnitary b : Matrix (Fin p) (Fin p) ℂ) a s = conj ((b a).ofLp s) := by
  change b.toBasis.toMatrix (EuclideanSpace.basisFun (Fin p) ℂ) a s = _
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  simp [RCLike.inner_apply]

section Marginal

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [NeZero p] [Fintype V] in
private theorem denseBath_activeGram_basisRows (W : V → Matrix.unitaryGroup (Fin p) ℂ)
    (A : SiteRows G D p) (v : V) : activeGram (basisRows W A) v = activeGram A v := by
  ext i j
  let U := (W v : Matrix (Fin p) (Fin p) ℂ)
  have hDot := Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitary (W v).property
    (fun s ↦ A v s j) (fun s ↦ A v s i)
  change (p : ℂ)⁻¹ * (∑ s, (U *ᵥ (fun a ↦ A v a i)) s * conj ((U *ᵥ (fun a ↦ A v a j)) s)) = _
  simpa only [dotProduct, Pi.star_apply, Complex.star_def, activeGram, Matrix.of_apply, mul_comm] using
    congrArg ((p : ℂ)⁻¹ * ·) hDot

omit [NeZero p] in
/-- Changing the physical bases outside a sharp history leaves every
partially contracted weight of that history unchanged. -/
theorem partialContraction_bornDefect_basisRows_congr
    (W W' : V → Matrix.unitaryGroup (Fin p) ℂ) (A : SiteRows G D p)
    (H U : Finset V) (y : H → Fin p) (hW : Set.EqOn W W' (↑H : Set V)) :
    partialContraction (bornDefectRows (basisRows W A) H y) U =
      partialContraction (bornDefectRows (basisRows W' A) H y) U := by
  have hOperators : activityOperators (bornDefectRows (basisRows W A) H y) U =
      activityOperators (bornDefectRows (basisRows W' A) H y) U := by
    funext v
    by_cases hv : v ∈ U
    · simp only [activityOperators, hv, ite_true]
      by_cases hH : v ∈ H
      · have hRows : bornDefectRows (basisRows W A) H y v =
            bornDefectRows (basisRows W' A) H y v := by
          funext a i
          simp only [bornDefectRows, dite_eq_left hH, basisRows, hW hH]
        simp only [activeGram, hRows]
      · have hRows (B : SiteRows G D p) : bornDefectRows B H y v = B v := by
          funext a i
          simp only [bornDefectRows, dite_eq_right hH]
        simpa only [activeGram, hRows] using
          (denseBath_activeGram_basisRows W A v).trans (denseBath_activeGram_basisRows W' A v).symm
    · simp only [activityOperators, hv, ite_false]
  simp only [partialContraction, hOperators]

/-- Project the reported physical vectors onto their stipulated basis
vectors, leave unreported coordinates as traced registers, and normalize
by the original input norm. -/
def denseBathOrderedBasisHistoryMass {k : ℕ} (b : V → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (A : SiteRows G D p) (e : Fin k ↪ V) (h : Fin k → Fin p) : ℝ :=
  let H := reportedSites e
  let y := sharpOrderedLabels e h
  let B : SiteRows G D p := fun v a i ↦ if hv : v ∈ H then
    ∑ s, conj ((b v (y ⟨v, hv⟩)).ofLp s) * A v s i else A v a i
  partialContraction B Finset.univ / partialContraction A Finset.univ / (p : ℝ) ^ H.card

omit [NeZero p] in
/-- The physical basis marginal equals the exact sharp marginal of the
rotated rows, including when only some sites are reported. -/
theorem denseBathOrderedBasisHistoryMass_eq {k : ℕ}
    (b : V → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (A : SiteRows G D p) (e : Fin k ↪ V) :
    denseBathOrderedBasisHistoryMass b A e =
      sharpOrderedHistoryMass (basisRows (fun v ↦ denseBathBasisUnitary (b v)) A) e := by
  funext h
  let W (v : V) := denseBathBasisUnitary (b v)
  let H := reportedSites e
  let y := sharpOrderedLabels e h
  let B : SiteRows G D p := fun v a i ↦ if hv : v ∈ H then
    ∑ s, conj ((b v (y ⟨v, hv⟩)).ofLp s) * A v s i else A v a i
  have hNorm : partialContraction (basisRows W A) Finset.univ = partialContraction A Finset.univ := by
    unfold partialContraction
    congr 3
    funext v
    simpa only [activityOperators, Finset.mem_univ, ite_true] using denseBath_activeGram_basisRows W A v
  have hProjected : partialContraction B Finset.univ =
      partialContraction (bornDefectRows (basisRows W A) H y) Finset.univ := by
    have hOp : activityOperators B Finset.univ =
        activityOperators (bornDefectRows (basisRows W A) H y) Finset.univ := by
      funext v
      simp only [activityOperators, Finset.mem_univ, ite_true]
      by_cases hv : v ∈ H
      · have hRows : B v = bornDefectRows (basisRows W A) H y v := by
          funext a i
          simp [B, bornDefectRows, hv, basisRows, W, denseBathBasisUnitary_apply]
        simp only [activeGram, hRows]
      · have hRows : B v = A v := by funext a i; simp [B, hv]
        have hDefect : bornDefectRows (basisRows W A) H y v = basisRows W A v := by
          funext a i
          simp [bornDefectRows, hv]
        calc
          _ = activeGram A v := by simp only [activeGram, hRows]
          _ = activeGram (basisRows W A) v := (denseBath_activeGram_basisRows W A v).symm
          _ = _ := by simp only [activeGram, hDefect]
    simp only [partialContraction, hOp]
  change partialContraction B Finset.univ / partialContraction A Finset.univ / (p : ℝ) ^ H.card =
    partialContraction (bornDefectRows (basisRows W A) H y) Finset.univ /
      partialContraction (basisRows W A) Finset.univ / (p : ℝ) ^ H.card
  rw [hProjected, hNorm]

end Marginal

/-- The counted dense sampler approximates the actual Born marginal in any
stipulated orthonormal basis, with one rotation per Gaussian draw. -/
theorem countedDenseBathSampler_orthonormalBasis_transfer {k : ℕ}
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (e : Fin k ↪ TorusVertex L L) (hD : 2 ≤ D) {r : ℕ} (hr : 0 < r) {ε η : ℝ}
    (hComputational : DenseBathComputationalSamplingBound (D := D) (p := p) e r ε η) :
    let W (v : TorusVertex L L) := denseBathBasisUnitary (b v)
    (∀ (A : SquareTorusRows L D p) (u : Fin k → unitInterval),
      (countedDenseBathTranscriptInBasis W A e hr u).run.2.toAdd ≤ denseBathBasisRowsCount L D p +
        k * p * ((6 * p + 27) * (L * L) * D ^ (32 * r + 32) + 4)) ∧
    (gaussianGraphLaw (torusGraph L L) D p).real {z |
      ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
        (countedDenseBathTranscriptMassInBasis W (gaussianGraphRows z) e hr)} ≤ η := by
  intro W
  simp_rw [denseBathOrderedBasisHistoryMass_eq]
  exact countedDenseBathSampler_basis_transfer W e hD hr hComputational

/-- Mass of the computational-basis counted output at the same radius. -/
def countedDenseBathComputationalTranscriptMass {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) (h : Fin k → Fin p) : ℝ :=
  ((Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
    {u | (countedDenseBathTranscript A e hr u).run.1 = h}).toReal

theorem countedDenseBathTranscriptMassInBasis_eq_computational {k : ℕ}
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) :
    countedDenseBathTranscriptMassInBasis W A e hr =
      countedDenseBathComputationalTranscriptMass (basisRows W A) e hr := by
  funext h
  simp only [countedDenseBathTranscriptMassInBasis, countedDenseBathComputationalTranscriptMass,
    measureReal_def, run_countedDenseBathTranscriptInBasis]

/-- The failure bound stated using the actual computational-basis run. -/
def DenseBathComputationalOutputSamplingBound {k : ℕ} (e : Fin k ↪ TorusVertex L L) (r : ℕ)
    (hr : 0 < r) (ε η : ℝ) : Prop :=
  (gaussianGraphLaw (torusGraph L L) D p).real {z |
    ε < finiteTV (sharpOrderedHistoryMass (gaussianGraphRows z) e)
      (countedDenseBathComputationalTranscriptMass (gaussianGraphRows z) e hr)} ≤ η

/-- Transfer a failure bound on actual counted computational-basis outputs
to any predetermined family of orthonormal bases. -/
theorem countedDenseBathSampler_orthonormalBasis_transfer_of_output_bound {k : ℕ}
    (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (e : Fin k ↪ TorusVertex L L) (hD : 2 ≤ D) {r : ℕ} (hr : 0 < r) {ε η : ℝ}
    (hComputational : DenseBathComputationalOutputSamplingBound (D := D) (p := p) e r hr ε η) :
    let W (v : TorusVertex L L) := denseBathBasisUnitary (b v)
    (∀ (A : SquareTorusRows L D p) (u : Fin k → unitInterval),
      (countedDenseBathTranscriptInBasis W A e hr u).run.2.toAdd ≤ denseBathBasisRowsCount L D p +
        k * p * ((6 * p + 27) * (L * L) * D ^ (32 * r + 32) + 4)) ∧
    (gaussianGraphLaw (torusGraph L L) D p).real {z |
      ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
        (countedDenseBathTranscriptMassInBasis W (gaussianGraphRows z) e hr)} ≤ η := by
  intro W
  refine ⟨fun A u ↦ countedDenseBathTranscriptInBasis_cost W A e hD hr u, ?_⟩
  simp_rw [denseBathOrderedBasisHistoryMass_eq, countedDenseBathTranscriptMassInBasis_eq_computational]
  rw [denseBath_basisRows_measureReal W (E := fun A ↦
    ε < finiteTV (sharpOrderedHistoryMass A e) (countedDenseBathComputationalTranscriptMass A e hr))]
  exact hComputational

end PEPSProofs.ReadoutBorn

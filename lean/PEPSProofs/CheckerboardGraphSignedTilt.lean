import PEPSProofs.CheckerboardSpectatorMixedHaar
import PEPSProofs.CheckerboardRaySpectrum

/-! The three Gaussian readouts in the signed term share the root draw.
The positive Laplace direction acts separately on the physical row blocks. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Matrix NNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {I : Type*} [Fintype I] {p k n : ℕ}

private theorem gaussianProbeTrace_add (A B : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    gaussianProbeTrace (A + B) g = gaussianProbeTrace A g + gaussianProbeTrace B g := by
  simp only [gaussianProbeTrace, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private theorem gaussianProbeTrace_real_smul (r : ℝ) (A : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    gaussianProbeTrace (r • A) g = r * gaussianProbeTrace A g := by
  simp only [gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]

private def rowBlockIndex (e : Fin n ≃ Fin p × Fin k) : Fin n × I ≃ Fin p × (Fin k × I) :=
  (e.prodCongr (Equiv.refl I)).trans (Equiv.prodAssoc _ _ _)

set_option maxHeartbeats 600000 in
/-- A full-row probe is the average of the block probes after any physical
row relabeling that leaves the incoming index unchanged. -/
private theorem gaussianProbeTrace_rowBlockIndex (e : Fin n ≃ Fin p × Fin k) (hn : n = p * k)
    (A : Matrix I I ℂ) (g : Sample (Fin n × I)) :
    gaussianProbeTrace A g =
      (p : ℝ)⁻¹ * ∑ s : Fin p, gaussianProbeTrace A (closedRowBlock s (reindexSample (rowBlockIndex e) g)) := by
  let u := reindexSample (rowBlockIndex (I := I) e) g
  have hCoord (q : Fin p × Fin k) (i : I) :
      coordinate (q.2, i) (closedRowBlock q.1 u) = coordinate (e.symm q, i) g := by
    rw [coordinate_closedRowBlock, coordinate_reindexSample]
    rfl
  have hEntry (i j : I) : gaussianProbeMatrix g i j =
      (p : ℂ)⁻¹ * ∑ s : Fin p, gaussianProbeMatrix (closedRowBlock s u) i j := by
    simp only [gaussianProbeMatrix_apply, gaussianSiteEntry]
    rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have h (s : Fin p) (r : Fin k) (i : I) := hCoord (s, r) i
    simp_rw [h]
    have hnC : (n : ℂ) = (p : ℂ) * (k : ℂ) := by exact_mod_cast hn
    simp only [hnC, _root_.mul_inv_rev, ← Finset.mul_sum]
    ring
  have hMatrix : gaussianProbeMatrix g = (p : ℂ)⁻¹ • ∑ s : Fin p, gaussianProbeMatrix (closedRowBlock s u) := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hEntry i j
  simp only [gaussianProbeTrace, hMatrix, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  rfl

/-- At a measured root, the baseline denominator contributes its divided
mass to every physical block. The two projected denominators contribute
only to the prescribed block of the same Gaussian tensor. -/
def checkerboardRootRayBlocks (s : Fin p) (A A₀ A' : Matrix I I ℂ) (α β γ : ℝ) (u : Fin p) :
    Matrix I I ℂ :=
  (β * (p : ℝ)⁻¹) • A₀ + if u = s then α • A + γ • A' else 0

omit [Fintype I] in
theorem checkerboardRootRayBlocks_posSemidef (s : Fin p) (A A₀ A' : Matrix I I ℂ)
    (hA : A.PosSemidef) (hA₀ : A₀.PosSemidef) (hA' : A'.PosSemidef)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (u : Fin p) :
    (checkerboardRootRayBlocks s A A₀ A' α β γ u).PosSemidef := by
  classical
  have hBase : ((β * (p : ℝ)⁻¹) • A₀).PosSemidef :=
    hA₀.smul (mul_nonneg hβ (inv_nonneg.mpr (Nat.cast_nonneg p)))
  unfold checkerboardRootRayBlocks
  split
  · exact hBase.add ((hA.smul hα).add (hA'.smul hγ))
  · rwa [add_zero]

private theorem checkerboardRootRayBlocks_readout (s : Fin p) (A A₀ A' : Matrix I I ℂ)
    (α β γ : ℝ) (g : Sample (Fin p × (Fin k × I))) :
    (∑ u : Fin p, gaussianProbeTrace (checkerboardRootRayBlocks s A A₀ A' α β γ u) (closedRowBlock u g)) =
      α * gaussianProbeTrace A (closedRowBlock s g) +
        β * ((p : ℝ)⁻¹ * ∑ u : Fin p, gaussianProbeTrace A₀ (closedRowBlock u g)) +
        γ * gaussianProbeTrace A' (closedRowBlock s g) := by
  let e (u : Fin p) := gaussianProbeTrace (if u = s then α • A + γ • A' else 0) (closedRowBlock u g)
  have hSum : (∑ u : Fin p, e u) = e s := by
    apply Finset.sum_eq_single_of_mem s (Finset.mem_univ s)
    intro u _ hu
    simp [e, hu, gaussianProbeTrace]
  simp only [checkerboardRootRayBlocks, gaussianProbeTrace_add, gaussianProbeTrace_real_smul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + (∑ u, e u) = _
  rw [hSum]
  simp [e, gaussianProbeTrace_add, gaussianProbeTrace_real_smul]
  ring

private def rowPhysicalIndex (I : Type*) (p k : ℕ) :
    Fin p × (Fin k × I) ≃ Fin k × (I × Fin p) :=
  (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)

private theorem gaussianProbeTrace_blockDiagonal (B : Fin p → Matrix I I ℂ)
    (g : Sample (Fin p × (Fin k × I))) :
    gaussianProbeTrace (Matrix.blockDiagonal B) (reindexSample (rowPhysicalIndex I p k) g) =
      ∑ u : Fin p, gaussianProbeTrace (B u) (closedRowBlock u g) := by
  let R := reindexSample (rowPhysicalIndex I p k)
  have hMatrix (i j : I) (u : Fin p) :
      gaussianProbeMatrix (R g) (i, u) (j, u) = gaussianProbeMatrix (closedRowBlock u g) i j := by
    simp only [R, gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_closedRowBlock, coordinate_reindexSample]
    rfl
  have hTerm (i j : I) (u : Fin p) :
      (∑ v : Fin p, Matrix.blockDiagonal B (i, u) (j, v) * gaussianProbeMatrix (R g) (j, v) (i, u)) =
        B u i j * gaussianProbeMatrix (closedRowBlock u g) j i := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · simp [Matrix.blockDiagonal_apply, hMatrix]
    · intro v _ hv
      simp [Matrix.blockDiagonal_apply, Ne.symm hv]
  change gaussianProbeTrace (Matrix.blockDiagonal B) (R g) = _
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Fintype.sum_prod_type, hTerm]
  exact Finset.sum_comm

private def physicalBlockUnitary [DecidableEq I] (U : Fin p → unitaryGroup I ℂ) :
    unitaryGroup (I × Fin p) ℂ := by
  let B (u : Fin p) := (U u).val
  refine ⟨Matrix.blockDiagonal B, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext u
  exact Unitary.coe_mul_star_self (U u)

private theorem gaussianProbeTrace_diagonal_readout [DecidableEq I] (w : I → ℝ)
    (g : Sample (Fin k × I)) :
    gaussianProbeTrace (Matrix.diagonal (fun i ↦ (w i : ℂ))) g =
      checkerboardGaussianRayReadout (fun q : Fin k × I ↦ (k : ℝ)⁻¹ * w q.2) g := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Complex.re_ofReal_mul, Complex.re_sum, gaussianProbeMatrix_apply, gaussianSiteEntry,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [checkerboardGaussianRayReadout, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

def checkerboardRootRotation [DecidableEq I] (k : ℕ) (U : Fin p → unitaryGroup I ℂ) :=
  gaussianRotateRows k (physicalBlockUnitary U) ∘ reindexSample (rowPhysicalIndex I p k)

/-- Diagonalize the positive coefficient in each measured physical block.
A single Gaussian measure-preserving map puts the entire weighted readout
in these eigenbases, retaining the repeated eigenvalues on all rows. -/
theorem checkerboardRootRay_rotate [DecidableEq I] (B : Fin p → Matrix I I ℂ)
    (hB : ∀ u, (B u).PosSemidef) :
    let μ (u : Fin p) (i : I) := (k : ℝ)⁻¹ * (hB u).isHermitian.eigenvalues i
    let R := checkerboardRootRotation k (fun u ↦ (hB u).isHermitian.eigenvectorUnitary)
    MeasurePreserving R (law (Fin p × (Fin k × I))) (law (Fin k × (I × Fin p))) ∧
    (∀ q : Fin k × (I × Fin p), 0 ≤ μ q.2.2 q.2.1) ∧
    ∀ g,
      (∑ u : Fin p, gaussianProbeTrace (B u) (closedRowBlock u g)) =
        checkerboardGaussianRayReadout (fun q : Fin k × (I × Fin p) ↦ μ q.2.2 q.2.1) (R g) := by
  intro μ R
  let U (u : Fin p) := (hB u).isHermitian.eigenvectorUnitary
  let W := physicalBlockUnitary U
  refine ⟨(gaussianRotateRows_measurePreserving k W).comp (reindexSample_measurePreserving _), ?_, ?_⟩
  · intro q
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) ((hB q.2.2).eigenvalues_nonneg q.2.1)
  · have hDiag (u : Fin p) : (U u).valᴴ * B u * (U u).val =
        Matrix.diagonal (fun i ↦ ((hB u).isHermitian.eigenvalues i : ℂ)) := by
      have h := (hB u).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    have hD : W.valᴴ * Matrix.blockDiagonal B * W.val =
        Matrix.diagonal (fun q : I × Fin p ↦ ((hB q.2).isHermitian.eigenvalues q.1 : ℂ)) := by
      simp only [W, physicalBlockUnitary, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hDiag]
      ext ⟨i, u⟩ ⟨j, v⟩
      by_cases huv : u = v
      · subst v
        simp [Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
      · simp [Matrix.blockDiagonal_apply, huv]
    intro g
    rw [← gaussianProbeTrace_blockDiagonal B, ← gaussianProbeTrace_conjugate W, hD]
    exact gaussianProbeTrace_diagonal_readout _ _

/-- Existence form for arguments that only use the readout. -/
theorem checkerboardRootRay_diagonalize [DecidableEq I] (B : Fin p → Matrix I I ℂ)
    (hB : ∀ u, (B u).PosSemidef) :
    let μ (u : Fin p) (i : I) := (k : ℝ)⁻¹ * (hB u).isHermitian.eigenvalues i
    ∃ R : Sample (Fin p × (Fin k × I)) → Sample (Fin k × (I × Fin p)),
      MeasurePreserving R (law (Fin p × (Fin k × I))) (law (Fin k × (I × Fin p))) ∧
      (∀ q : Fin k × (I × Fin p), 0 ≤ μ q.2.2 q.2.1) ∧
      ∀ g,
        (∑ u : Fin p, gaussianProbeTrace (B u) (closedRowBlock u g)) =
          checkerboardGaussianRayReadout (fun q : Fin k × (I × Fin p) ↦ μ q.2.2 q.2.1) (R g) := by
  exact ⟨_, checkerboardRootRay_rotate (k := k) B hB⟩

/-- Positive radial tilting of the shared spectral sample has exactly the
Gaussian scaling with covariance coefficients `(1 + t * μ)⁻¹`. -/
theorem checkerboardGraphSpectral_tilt_integral (eigenvalue : I → ℝ) (hμ : ∀ i, 0 ≤ eigenvalue i)
    {t : ℝ} (ht : 0 ≤ t) (f : Sample I → ℝ) (hf : Measurable f) :
    let u (i : I) : ℝ≥0 := ⟨t * eigenvalue i, mul_nonneg ht (hμ i)⟩
    (∫ g, Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) * f g ∂law I) =
      checkerboardGaussianRayNormalizer eigenvalue t *
        (∫ g, f (deletionGaussianScale u g) ∂law I) := by
  intro u
  let mass := ∏ i, (1 + t * eigenvalue i)
  have hPos (i : I) : 0 < 1 + t * eigenvalue i :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg ht (hμ i)))
  have hMass : 0 < mass := Finset.prod_pos fun i _ ↦ hPos i
  have hNormalizer : checkerboardGaussianRayNormalizer eigenvalue t = mass⁻¹ := by
    simp only [checkerboardGaussianRayNormalizer, mass, Finset.prod_inv_distrib]
  have hu (i : I) : (u i : ℝ) = t * eigenvalue i := rfl
  have hWeight (g : Sample I) : deletionComplexTiltWeight u g =
      mass * Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) := by
    rw [deletionComplexTiltWeight, Finset.prod_mul_distrib, ← Real.exp_sum]
    simp only [hu, mass, checkerboardGaussianRayReadout, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hNormalizer, ← deletion_complex_gaussian_tilt u f hf, ← integral_const_mul]
  congr 1
  funext g
  rw [hWeight, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hMass.ne', one_mul]

/-- Transport the normalized tilt along the measure-preserving map of the
actual root sample to its physical-block eigenbasis. -/
theorem checkerboardGraphSpectral_tilt_reindex {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {R : Ω → Sample I} (hR : MeasurePreserving R ν (law I)) {Y : Ω → ℝ}
    (eigenvalue : I → ℝ) (hμ : ∀ i, 0 ≤ eigenvalue i)
    (hY : ∀ z, Y z = checkerboardGaussianRayReadout eigenvalue (R z))
    {t : ℝ} (ht : 0 ≤ t) (f : Sample I → ℝ) (hf : Measurable f) :
    let u (i : I) : ℝ≥0 := ⟨t * eigenvalue i, mul_nonneg ht (hμ i)⟩
    (∫ z, Real.exp (-(t * Y z)) * f (R z) ∂ν) =
      checkerboardGaussianRayNormalizer eigenvalue t *
        (∫ g, f (deletionGaussianScale u g) ∂law I) := by
  intro u
  have hReadout : Measurable (checkerboardGaussianRayReadout eigenvalue) := by
    change Measurable (fun g : Sample I ↦ ∑ i, eigenvalue i * ‖coordinate i g‖ ^ 2)
    simp only [coordinate_apply]
    fun_prop
  let U (g : Sample I) := Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) * f g
  have hU : Measurable U := ((hReadout.const_mul t).neg.exp).mul hf
  have hMapMeas : AEStronglyMeasurable U (Measure.map R ν) := hU.aestronglyMeasurable
  have hMap := integral_map hR.aemeasurable hMapMeas
  rw [hR.map_eq] at hMap
  simp_rw [hY]
  exact hMap.symm.trans (checkerboardGraphSpectral_tilt_integral eigenvalue hμ ht f hf)

section Measurability

variable {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]

private theorem measurable_matrixEntry {J K : Type*} {M : Ω → Matrix J K ℂ}
    (hM : Measurable M) (i : J) (j : K) : Measurable (fun z ↦ M z i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)

omit [Fintype I] in
private theorem measurable_signedPartialTrace {M : Ω → Matrix (I × R) (I × R) ℂ} (hM : Measurable M) :
    Measurable (fun z ↦ partialTraceRight (M z)) := by
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact Finset.measurable_fun_sum _ fun r _ ↦ measurable_matrixEntry hM (i, r) (j, r)

omit [Fintype I] in
private theorem measurable_signedReadRight (F : Matrix R R ℂ)
    {M : Ω → Matrix (I × R) (I × R) ℂ} (hM : Measurable M) :
    Measurable (fun z ↦ FrontierParseval.readRight (M z) F) := by
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [FrontierParseval.readRight_apply]
  exact Finset.measurable_fun_sum _ fun r _ ↦ Finset.measurable_fun_sum _ fun s _ ↦
    (measurable_matrixEntry hM (i, r) (j, s)).mul_const (F s r)

private theorem measurable_signedRowPairing (H : Matrix (Fin k) (Fin k) ℂ)
    {g : Ω → Sample (Fin k × I)} (hg : Measurable g) {B : Ω → Matrix I I ℂ} (hB : Measurable B) :
    Measurable (fun z ↦ (deletionRowOutput (B z) (g z) * H).trace) := by
  classical
  have hCoord (a : Fin k × I) : Measurable (fun z ↦ coordinate a (g z)) := by
    have h : Measurable (coordinate a : Sample (Fin k × I) → ℂ) := by
      change Measurable (fun g ↦ coordinate a g)
      simp only [coordinate_apply]
      fun_prop
    exact h.comp hg
  simp only [← deletionRowOutput_pairing, deletionRawQuadratic, deletionRowCoefficient]
  refine Finset.measurable_fun_sum _ fun q _ ↦ ?_
  exact ((measurable_const.mul (measurable_matrixEntry hB q.1.2 q.2.2)).div_const _).mul
    ((hCoord q.1).mul (Complex.continuous_conj.measurable.comp (hCoord q.2)))

private theorem measurable_signedRowTrace {g : Ω → Sample (Fin k × I)} (hg : Measurable g)
    {B : Ω → Matrix I I ℂ} (hB : Measurable B) :
    Measurable (fun z ↦ (deletionRowOutput (B z) (g z)).trace) := by
  classical
  simpa only [Matrix.mul_one] using measurable_signedRowPairing (1 : Matrix (Fin k) (Fin k) ℂ) hg hB

set_option maxHeartbeats 700000 in
/-- The signed integrand is jointly measurable in both appearances of the
root sample and all three cavity inputs, including at zero denominators. -/
theorem measurable_checkerboardRectangularSignedTerm {a a₀ b : ℕ}
    {g : Ω → Sample (Fin (a * b) × I)} {g₀ : Ω → Sample (Fin (a₀ * b) × I)}
    {T T' T₀ : Ω → Matrix (I × R) (I × R) ℂ} (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ)
    (hg : Measurable g) (hg₀ : Measurable g₀)
    (hT : Measurable T) (hT' : Measurable T') (hT₀ : Measurable T₀) :
    Measurable (fun z ↦ checkerboardRectangularSignedTerm (g z) (g₀ z) (T z) (T' z) (T₀ z) H F) := by
  have hΔ : Measurable (fun z ↦ T z - T' z) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_matrixEntry hT i j).sub (measurable_matrixEntry hT' i j)
  let ℋ := FrontierHaar.bathLift a H
  have hd := measurable_signedRowTrace hg (measurable_signedPartialTrace hΔ)
  have hm := measurable_signedRowPairing ℋ hg (measurable_signedReadRight F hΔ)
  have hb := measurable_signedRowPairing ℋ hg (measurable_signedReadRight F hT')
  have hz := Complex.continuous_re.measurable.comp
    (measurable_signedRowTrace hg (measurable_signedPartialTrace hT))
  have hz' := Complex.continuous_re.measurable.comp
    (measurable_signedRowTrace hg (measurable_signedPartialTrace hT'))
  have hz₀ := Complex.continuous_re.measurable.comp
    (measurable_signedRowTrace hg₀ (measurable_signedPartialTrace hT₀))
  exact (Complex.continuous_re.measurable.comp ((hd.mul
    (Complex.continuous_conj.measurable.comp hm)).mul hb)).div ((hz.mul hz₀).mul hz')

end Measurability

section Graph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev RootInput (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev RootRows (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1
private abbrev RootFullRows (c : Cut G) (x : V) (D p : ℕ) := (p * D ^ (c.profile x).2) * D ^ (c.profile x).1
private abbrev ChildMatrix (c : Cut G) (x : V) (D : ℕ) :=
  Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ

private theorem checkerboardRoot_numbering (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ∃ e : Fin (RootFullRows c x D p) ≃ Fin p × Fin (RootRows c x D),
      ∀ (z : gaussianGraphSiteSample G D p x) (s : Fin p),
        checkerboardSliceSample c x hx s z =
          closedRowBlock s (reindexSample (rowBlockIndex e) (checkerboardFullSample c x hx z)) := by
  refine ⟨?_, ?_⟩
  swap
  intro z s
  unfold checkerboardSliceSample rowBlockIndex
  rfl

/-- Root-input coefficient of a normalized actual child cut state. The
transpose follows the root-output convention in the Gaussian bridge. -/
def checkerboardRootInputCoefficient (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (K : ChildMatrix c x D) : Matrix (RootInput c x D) (RootInput c x D) ℂ :=
  (partialTraceRight (checkerboardChildMarginal c x hx K))ᵀ

theorem checkerboardRootInputCoefficient_posSemidef (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (K : ChildMatrix c x D) (hK : K.PosSemidef) :
    (checkerboardRootInputCoefficient c x hx K).PosSemidef := by
  exact (((hK.submatrix _).partialTraceRight).partialTraceRight).transpose

theorem checkerboardRootInputCoefficient_trace (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hU : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    (checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U)).trace = 1 := by
  rw [checkerboardRootInputCoefficient, Matrix.trace_transpose, Matrix.trace_partialTraceRight]
  exact (checkerboardChildMarginal_density c x hx A U hU).2

/-- At a fixed exterior, the three root-input coefficients stay fixed
when the fresh root tensor changes. This applies to either projected or
ordinary site rows. -/
theorem checkerboardRootInputCoefficient_congr_off_root (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A B : SiteRows G D p) (U : Finset V) (hAB : ∀ v ≠ x, A v = B v) :
    checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U) =
      checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState B U) := by
  simp only [checkerboardRootInputCoefficient,
    checkerboardChildMarginal_congr_off_root c x hx A B U hAB]

/-- Coupling of the three normalized readouts at the measured root, at
each fixed configuration of the exterior tensors and each fixed ray. -/
theorem checkerboardGraphRootRay_slice (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (K K₀ K' : ChildMatrix c x D) (α β γ : ℝ) :
    ∃ R : gaussianGraphSiteSample G D p x → Sample (Fin p × (Fin (RootRows c x D) × RootInput c x D)),
      MeasurePreserving R (gaussianGraphSiteLaw G D p x)
        (law (Fin p × (Fin (RootRows c x D) × RootInput c x D))) ∧
      (∀ z, checkerboardSliceSample c x hx s z = closedRowBlock s (R z)) ∧
      ∀ z,
        let A := checkerboardRootInputCoefficient c x hx K
        let A₀ := checkerboardRootInputCoefficient c x hx K₀
        let A' := checkerboardRootInputCoefficient c x hx K'
        α * gaussianProbeTrace A (checkerboardSliceSample c x hx s z) +
          β * gaussianProbeTrace A₀ (checkerboardFullSample c x hx z) +
          γ * gaussianProbeTrace A' (checkerboardSliceSample c x hx s z) =
        ∑ u : Fin p, gaussianProbeTrace (checkerboardRootRayBlocks s A A₀ A' α β γ u)
          (closedRowBlock u (R z)) := by
  obtain ⟨e, he⟩ := checkerboardRoot_numbering (D := D) (p := p) c x hx
  let R := reindexSample (rowBlockIndex (I := RootInput c x D) e) ∘ checkerboardFullSample c x hx
  refine ⟨R, (reindexSample_measurePreserving _).comp
    (checkerboardFullSample_measurePreserving c x hx), (fun z ↦ he z s), ?_⟩
  intro z A A₀ A'
  rw [he z s, gaussianProbeTrace_rowBlockIndex e (Nat.mul_assoc _ _ _) A₀, ← checkerboardRootRayBlocks_readout]
  rfl

/-- The coupling without the extra identity for the selected slice. -/
theorem checkerboardGraphRootRay_pointwise (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (K K₀ K' : ChildMatrix c x D) (α β γ : ℝ) :
    ∃ R : gaussianGraphSiteSample G D p x → Sample (Fin p × (Fin (RootRows c x D) × RootInput c x D)),
      MeasurePreserving R (gaussianGraphSiteLaw G D p x)
        (law (Fin p × (Fin (RootRows c x D) × RootInput c x D))) ∧
      ∀ z,
        let A := checkerboardRootInputCoefficient c x hx K
        let A₀ := checkerboardRootInputCoefficient c x hx K₀
        let A' := checkerboardRootInputCoefficient c x hx K'
        α * gaussianProbeTrace A (checkerboardSliceSample c x hx s z) +
          β * gaussianProbeTrace A₀ (checkerboardFullSample c x hx z) +
          γ * gaussianProbeTrace A' (checkerboardSliceSample c x hx s z) =
        ∑ u : Fin p, gaussianProbeTrace (checkerboardRootRayBlocks s A A₀ A' α β γ u)
          (closedRowBlock u (R z)) := by
  obtain ⟨R, hR, -, h⟩ := checkerboardGraphRootRay_slice c x hx s K K₀ K' α β γ
  exact ⟨R, hR, h⟩

/-- The measured root has a diagonal representation of the actual mixed
ray on a standard Gaussian with no duplication of the root draw. -/
theorem checkerboardGraphRootRay_spectral (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (K K₀ K' : ChildMatrix c x D) (hK : K.PosSemidef) (hK₀ : K₀.PosSemidef)
    (hK' : K'.PosSemidef) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let J := Fin (RootRows c x D) × (RootInput c x D × Fin p)
    ∃ (μ : Fin p → RootInput c x D → ℝ)
      (R : gaussianGraphSiteSample G D p x → Sample J),
      MeasurePreserving R (gaussianGraphSiteLaw G D p x) (law J) ∧
      (∀ u i, 0 ≤ μ u i) ∧
      ∀ z,
        let A := checkerboardRootInputCoefficient c x hx K
        let A₀ := checkerboardRootInputCoefficient c x hx K₀
        let A' := checkerboardRootInputCoefficient c x hx K'
        α * gaussianProbeTrace A (checkerboardSliceSample c x hx s z) +
          β * gaussianProbeTrace A₀ (checkerboardFullSample c x hx z) +
          γ * gaussianProbeTrace A' (checkerboardSliceSample c x hx s z) =
        checkerboardGaussianRayReadout (fun q : J ↦ μ q.2.2 q.2.1) (R z) := by
  classical
  intro J
  let A := checkerboardRootInputCoefficient c x hx K
  let A₀ := checkerboardRootInputCoefficient c x hx K₀
  let A' := checkerboardRootInputCoefficient c x hx K'
  let B := checkerboardRootRayBlocks s A A₀ A' α β γ
  have hB : ∀ u, (B u).PosSemidef :=
    checkerboardRootRayBlocks_posSemidef s A A₀ A'
      (checkerboardRootInputCoefficient_posSemidef c x hx K hK)
      (checkerboardRootInputCoefficient_posSemidef c x hx K₀ hK₀)
      (checkerboardRootInputCoefficient_posSemidef c x hx K' hK') hα hβ hγ
  obtain ⟨R₁, hR₁, h₁⟩ := checkerboardGraphRootRay_pointwise c x hx s K K₀ K' α β γ
  obtain ⟨R₂, hR₂, -, h₂⟩ := checkerboardRootRay_diagonalize (k := RootRows c x D) B hB
  let μ (u : Fin p) (i : RootInput c x D) :=
    (RootRows c x D : ℝ)⁻¹ * (hB u).isHermitian.eigenvalues i
  refine ⟨μ, R₂ ∘ R₁, hR₂.comp hR₁, ?_, ?_⟩
  · intro u i
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ((hB u).eigenvalues_nonneg i)
  · intro z
    exact (h₁ z).trans (h₂ (R₁ z))

/-- Every retained row contributes the same covariance deficit; the
other physical blocks can only increase the joint log derivative. -/
theorem checkerboardGraphRootRay_retained_deficits (c : Cut G) (x : V)
    (s : Fin p) (μ : Fin p → RootInput c x D → ℝ) (hμ : ∀ u i, 0 ≤ μ u i)
    {t : ℝ} (ht : 0 ≤ t) :
    let w (q : Fin (RootRows c x D) × (RootInput c x D × Fin p)) := μ q.2.2 q.2.1
    (RootRows c x D : ℝ) * ∑ i, (1 - checkerboardRayCovariance (μ s) t i) ≤
      -t * deriv (checkerboardGaussianRayNormalizer w) t / checkerboardGaussianRayNormalizer w t := by
  intro w
  let rows : Fin (RootRows c x D) × RootInput c x D ↪
      Fin (RootRows c x D) × (RootInput c x D × Fin p) :=
    ⟨fun q ↦ (q.1, q.2, s), fun _ _ h ↦
      congrArg (fun a : Fin (RootRows c x D) × (RootInput c x D × Fin p) ↦ (a.1, a.2.1)) h⟩
  exact checkerboardRay_logDeriv_ge_selected_deficits w (μ s) (fun q ↦ hμ _ _)
    rows (fun _ ↦ rfl) ht

open FrontierFive.Cut (trace_gaussianBathRows_tensorMap)

set_option maxHeartbeats 850000 in
/-- The ordinary and projected graph insertions have the same bond
normalization. The three denominators of the rectangular signed term
are their normalized traces on the actual mixed root sample. -/
theorem checkerboardGraphRoot_fullSlice_normalized_traces [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (hxU : x ∈ U) (z : gaussianGraphSamples G D p) (K : ChildMatrix c x D) :
    let A := gaussianGraphRows z
    let X := checkerboardInsertion c x hx (activeGram (bornDefectRows A H h) x)
    let X₀ := checkerboardInsertion c x hx (activeGram A x)
    let k := (RootRows c x D : ℝ)
    (X K).trace.re = k * gaussianProbeTrace (checkerboardRootInputCoefficient c x hx K)
      (checkerboardSliceSample c x hx (h ⟨x, hxH⟩) (z x)) ∧
    (X₀ K).trace.re = k * gaussianProbeTrace (checkerboardRootInputCoefficient c x hx K)
      (checkerboardFullSample c x hx (z x)) := by
  intro A X X₀ k
  let e := ((c.rootSelectedNumberingAt x hx D).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin D))).trans (c.splitSelectedFrontier x).symm
  have hD := NeZero.pos D
  have hp := NeZero.pos p
  have hk : 0 < RootRows c x D := by dsimp [RootRows]; positivity
  have hk₀ : 0 < RootFullRows c x D p := by dsimp [RootFullRows]; positivity
  have hSlice := checkerboardInsertion_eq_sliceSample c x hx H U h hxH hxU z K
  have hFull := checkerboardInsertion_eq_fullSample c x hx U hxU z K
  dsimp only at hSlice hFull
  constructor
  · rw [← Matrix.trace_submatrix_equiv e, hSlice, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, trace_gaussianBathRows_tensorMap hk]
    rfl
  · rw [← Matrix.trace_submatrix_equiv e, hFull, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, trace_gaussianBathRows_tensorMap hk₀]
    rfl

open FrontierFive (indexedObservable)
open FrontierTracelessBasis (numberedObservable)

private abbrev SignedSpectatorSet (c : Cut G) (x : V) := (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev SignedActivity (c : Cut G) (x : V) := {U : Finset V // SignedSpectatorSet c x ⊆ U}

private abbrev GroupedInput (c : Cut G) (x : V) (D p : ℕ) :=
  Matrix ((c.fullDeletion x).GroupedLabels (SignedSpectatorSet c x) D p)
    ((c.fullDeletion x).GroupedLabels (SignedSpectatorSet c x) D p) ℂ

private def groupedInputTrace (c : Cut G) (x : V) (M : GroupedInput c x D p) : ChildMatrix c x D :=
  let e := (c.fullDeletion x).augmentedRegisterEquiv (SignedSpectatorSet c x)
  partialTraceRight (M.submatrix e e)

private theorem groupedInputTrace_eq_cutState (c : Cut G) (x : V)
    (A : SiteRows G D p) (U : SignedActivity c x) :
    groupedInputTrace c x ((c.fullDeletion x).groupedDensity A U.val (SignedSpectatorSet c x)) =
      (c.fullDeletion x).cutState A U.val := by
  rw [groupedInputTrace, Cut.groupedDensity, Matrix.submatrix_submatrix]
  let e := (c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) (SignedSpectatorSet c x)
  have he : e.symm ∘ e = id := funext fun q ↦ e.symm_apply_apply q
  rw [he, Matrix.submatrix_id_id]
  exact (c.fullDeletion x).partialTrace_augmentedState A U.val (SignedSpectatorSet c x) U.property

private theorem measurable_signedSubmatrix {Ω J K : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix J J ℂ} (hM : Measurable M) (e : K → J) :
    Measurable (fun z ↦ (M z).submatrix e e) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_matrixEntry hM (e i) (e j)

private theorem measurable_groupedInputTrace {Ω : Type*} [MeasurableSpace Ω]
    (c : Cut G) (x : V)
    {M : Ω → GroupedInput c x D p} (hM : Measurable M) :
    Measurable (fun z ↦ groupedInputTrace c x (M z)) := by
  exact measurable_signedPartialTrace (measurable_signedSubmatrix hM _)

private theorem measurable_signedChildMarginal {Ω : Type*} [MeasurableSpace Ω]
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    {M : Ω → ChildMatrix c x D} (hM : Measurable M) :
    Measurable (fun z ↦ checkerboardChildMarginal c x hx (M z)) := by
  exact measurable_signedPartialTrace (measurable_signedSubmatrix hM _)

/-- The actual measured-root cross summand, as a function of the original
root draw and the grouped cavity matrices used in mixed Haar averaging. -/
def checkerboardGraphMeasuredSignedFunctional (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (U U' U₀ : SignedActivity c x) (q : c.ContactCoordinate x D)
    (z : gaussianGraphSiteSample G D p x)
    (M₀ M : SignedActivity c x → GroupedInput c x D p) : ℝ :=
  let T (K : GroupedInput c x D p) := checkerboardChildMarginal c x hx (groupedInputTrace c x K)
  checkerboardRectangularSignedTerm (checkerboardSliceSample c x hx s z) (checkerboardFullSample c x hx z)
    (T (M U)) (T (M U')) (T (M₀ U₀)) (numberedObservable q.1) (indexedObservable q.2)

theorem measurable_checkerboardGraphMeasuredSignedFunctional (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) (U U' U₀ : SignedActivity c x) (q : c.ContactCoordinate x D) :
    Measurable (fun z : gaussianGraphSiteSample G D p x ×
      ((SignedActivity c x → GroupedInput c x D p) × (SignedActivity c x → GroupedInput c x D p)) ↦
      checkerboardGraphMeasuredSignedFunctional c x hx s U U' U₀ q z.1 z.2.1 z.2.2) := by
  refine measurable_checkerboardRectangularSignedTerm _ _
    ((checkerboardSliceSample_measurePreserving c x hx s).measurable.comp measurable_fst)
    ((checkerboardFullSample_measurePreserving c x hx).measurable.comp measurable_fst) ?_ ?_ ?_
  · exact measurable_signedChildMarginal c x hx (measurable_groupedInputTrace c x
      ((measurable_pi_apply U).comp (measurable_snd.comp measurable_snd)))
  · exact measurable_signedChildMarginal c x hx (measurable_groupedInputTrace c x
      ((measurable_pi_apply U').comp (measurable_snd.comp measurable_snd)))
  · exact measurable_signedChildMarginal c x hx (measurable_groupedInputTrace c x
      ((measurable_pi_apply U₀).comp (measurable_fst.comp measurable_snd)))

set_option maxHeartbeats 900000 in
/-- Applying the measurable Haar test to the actual grouped child
densities recovers exactly the original graph cross summand. -/
theorem checkerboardGraphMeasuredSignedFunctional_eq_actual [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' U₀ : SignedActivity c x) (hxU : x ∈ U.val)
    (q : c.ContactCoordinate x D) (z : gaussianGraphSamples G D p) :
    let s := h ⟨x, hxH⟩
    let d := c.fullDeletion x
    let A := gaussianGraphRows z
    let B := bornDefectRows A H h
    let X := checkerboardInsertion c x hx (activeGram B x)
    let X₀ := checkerboardInsertion c x hx (activeGram A x)
    checkerboardSpectatorOriginalFunctional c x H h
      (checkerboardGraphMeasuredSignedFunctional c x hx s U U' U₀ q) z =
    checkerboardGraphSignedTerm c x X X₀ (d.cutState B U.val) (d.cutState B U'.val)
      (d.cutState A U₀.val) (c.contactCoordinateEquiv x hx q) := by
  intro s d A B X X₀
  simp only [checkerboardSpectatorOriginalFunctional, checkerboardGraphMeasuredSignedFunctional,
    groupedInputTrace_eq_cutState]
  exact (checkerboardGraphSignedTerm_eq_sliceSample c x hx H U.val h hxH hxU z
    (d.cutState B U.val) (d.cutState B U'.val) (d.cutState A U₀.val) q).symm

/-- Exact independent mixed Haar averaging for the actual measured-root
cross summand, once integrability of the original cross summand is known. -/
theorem checkerboardGraphMeasuredSignedFunctional_haar_integral
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' U₀ : SignedActivity c x) (q : c.ContactCoordinate x D)
    (hInt : Integrable (checkerboardSpectatorOriginalFunctional c x H h
      (checkerboardGraphMeasuredSignedFunctional c x hx (h ⟨x, hxH⟩) U U' U₀ q))
      (gaussianGraphLaw G D p)) :
    let f := checkerboardGraphMeasuredSignedFunctional c x hx (h ⟨x, hxH⟩) U U' U₀ q
    let ν := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphLaw G D p)
    let g := checkerboardSpectatorRotatedFunctional c x hx H h f
    Integrable g ν ∧
      (∫ a, g a ∂ν) = ∫ z, checkerboardSpectatorOriginalFunctional c x H h f z ∂gaussianGraphLaw G D p :=
  checkerboardSpectator_integral_eq c x hx H h _
    (measurable_checkerboardGraphMeasuredSignedFunctional c x hx (h ⟨x, hxH⟩) U U' U₀ q) hInt

end Graph

end PEPSProofs.ReadoutBorn

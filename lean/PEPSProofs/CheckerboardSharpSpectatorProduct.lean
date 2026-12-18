import PEPSProofs.CheckerboardRootHaarSpectatorCollapsed
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Sharp spectator compression before applying the product Haar bound. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierHaar (Endpoint)

section HaarNumbering

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- Reindexing old spectator rows in both axes is a multiplicative map
of the original unitary group onto the numbered unitary group. -/
def checkerboardUnitaryNumbering (e : J ≃ K) : unitaryGroup J ℂ →* unitaryGroup K ℂ where
  toFun U := ⟨U.val.submatrix e.symm e.symm, submatrix_equiv_mem_unitary.mpr U.property⟩
  map_one' := Subtype.ext (Matrix.submatrix_one_equiv e.symm)
  map_mul' U W := Subtype.ext (Matrix.submatrix_mul_equiv U.val W.val e.symm e.symm e.symm).symm

/-- A change of finite row coordinates preserves normalized Haar
probability. This applies to both sharp and ordinary endpoint factors. -/
theorem checkerboardUnitaryNumbering_measurePreserving (e : J ≃ K) :
    MeasurePreserving (checkerboardUnitaryNumbering e) (unitaryHaar J) (unitaryHaar K) := by
  apply MonoidHom.measurePreserving
  · have hM : Continuous fun U : unitaryGroup J ℂ ↦ U.val.submatrix e.symm e.symm := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp continuous_subtype_val)
    exact hM.subtype_mk _
  · intro U
    refine ⟨⟨U.val.submatrix e e, submatrix_equiv_mem_unitary.mpr U.property⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change U.val (e (e.symm i)) (e (e.symm j)) = U.val i j
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · simp

end HaarNumbering


variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

/-- After compressing the fixed physical slice, a measured endpoint's
bath contains just its previously traced virtual labels. -/
def checkerboardSharpHaarEndpointAt [NeZero D] (c : Cut G) (hD : 1 < D)
    (v : c.AugmentedSite c.selectedEndpoints) : Endpoint D :=
  let o := (c.profile v.val.val).1
  let t := (c.profile v.val.val).2
  have ho : 0 < o := c.selectedEndpoints_profile_pos _ v.property
  have hbath : 0 < D ^ t := pow_pos (NeZero.pos D) _
  let hn : 1 < D ^ t * D ^ o :=
    (one_lt_pow₀ hD (Nat.ne_of_gt ho)).trans_le (Nat.le_mul_of_pos_left _ hbath)
  Endpoint.ofBasis D (D ^ t) o ho hn

/-- The bath and selected labels of a native sharp endpoint in the
coordinates used by the Haar observable. -/
def checkerboardSharpEndpointNumbering [NeZero D] (c : Cut G) (hD : 1 < D)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (c.ExposedAt v.val → Fin D) ≃ Fin (checkerboardSharpHaarEndpointAt c hD v).Dim := by
  classical
  let eSplit := Equiv.piEquivPiSubtypeProd (fun e : c.ExposedAt v.val ↦ c.IsSelected e.val)
    (fun _ ↦ Fin D)
  let eBath : (c.ExposedTraced v.val → Fin D) ≃ Fin (D ^ (c.profile v.val.val).2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, c.card_exposedTraced])
  exact (eSplit.trans (Equiv.prodComm _ _)).trans
    ((eBath.prodCongr (c.selectedLabelNumberingAt D v.val)).trans finProdFinEquiv)

/-- The native virtual Haar law on a sharp endpoint is exactly the
numbered law with the compressed bath size. -/
theorem checkerboardSharpEndpointNumbering_measurePreserving [NeZero D] (c : Cut G) (hD : 1 < D)
    (v : c.AugmentedSite c.selectedEndpoints)
    [DecidableEq (c.ExposedAt v.val → Fin D)] :
    MeasurePreserving (checkerboardUnitaryNumbering (checkerboardSharpEndpointNumbering c hD v))
      (unitaryHaar (c.ExposedAt v.val → Fin D))
      (unitaryHaar (Fin (checkerboardSharpHaarEndpointAt c hD v).Dim)) :=
  checkerboardUnitaryNumbering_measurePreserving _

private abbrev SharpRemaining (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) (D p : ℕ) :=
  (c.BoundaryEdge → Fin D) × ({w : c.AugmentedSite S // w ≠ v} → Fin p)

local instance (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) :
    Fintype {w : c.AugmentedSite S // w ≠ v} := Fintype.ofFinite _

/-- Trace away the redundant physical label at one sharp spectator
while retaining the actual augmented Born state on all other labels. -/
def checkerboardSharpBornCompressedState (c : Cut G) (A : SiteRows G D p)
    (H U S : Finset V) (h : H → Fin p) (v : c.AugmentedSite S) :
    Matrix (SharpRemaining c S v D p) (SharpRemaining c S v D p) ℂ :=
  let e := checkerboardSeparatePhysical c S v D p
  partialTraceLeft ((c.augmentedState (bornDefectRows A H h) U S).submatrix e e)

/-- The trace and positivity of the sharp cavity survive compression.
The separated physical factor of the original state remains exactly
rank one. -/
theorem checkerboardSharpBornCompressedState_properties [NeZero p]
    (c : Cut G) (A : SiteRows G D p) (H U S : Finset V) (h : H → Fin p)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ H) :
    let B := c.augmentedState (bornDefectRows A H h) U S
    let C := checkerboardSharpBornCompressedState c A H U S h v
    let e := checkerboardSeparatePhysical c S v D p
    C.PosSemidef ∧ C.trace = B.trace ∧ B.submatrix e e = checkerboardRepeatedPhysicalProjection p ⊗ₖ C := by
  intro B C e
  have hPos := (c.augmentedState_posSemidef (bornDefectRows A H h) U S).submatrix e
  refine ⟨hPos.partialTraceLeft, ?_, checkerboardAugmentedState_sharpPhysical_rankOne c A H U S h v hv⟩
  change (partialTraceLeft (B.submatrix e e)).trace = B.trace
  rw [trace_partialTraceLeft, trace_submatrix_equiv]

/-- Rotations and probes that act trivially on the repeated physical
label have the exact same trace pairing on the compressed sharp cavity. -/
theorem checkerboardSharpBornCompressedState_trace_pairing
    (c : Cut G) (A : SiteRows G D p) (H U S : Finset V) (h : H → Fin p) (v : c.AugmentedSite S)
    (W F : Matrix (SharpRemaining c S v D p) (SharpRemaining c S v D p) ℂ) :
    let e := checkerboardSeparatePhysical c S v D p
    let B := (c.augmentedState (bornDefectRows A H h) U S).submatrix e e
    let C := checkerboardSharpBornCompressedState c A H U S h v
    let P := (1 : Matrix (Fin p) (Fin p) ℂ)
    (((P ⊗ₖ W) * B * (P ⊗ₖ W)ᴴ) * (P ⊗ₖ F)).trace =
      (W * C * Wᴴ * F).trace := by
  intro e B C P
  let M := (P ⊗ₖ W) * B * (P ⊗ₖ W)ᴴ
  calc
    _ = (partialTraceLeft M * F).trace := (Matrix.trace_partialTraceLeft_mul F M).symm
    _ = _ := by
      have hP : Pᴴ * P = 1 := by simp [P]
      rw [show partialTraceLeft M = W * C * Wᴴ from
        Matrix.partialTraceLeft_kronecker_conj_of_left_isometry P W hP B]

/-- A product of Haar probes on any explicit retained-basis numbering
of the actual compressed sharp cavity pays the product of endpoint
factors times the original augmented trace squared. -/
theorem checkerboardSharpBornCompressedState_energy_le [NeZero p]
    {I : Type*} [Fintype I] [DecidableEq I] (es : List (Endpoint D))
    (c : Cut G) (A : SiteRows G D p) (H U S : Finset V) (h : H → Fin p)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ H)
    (e : I × FrontierHaar.BoundaryIndex es ≃ SharpRemaining c S v D p) :
    let B := c.augmentedState (bornDefectRows A H h) U S
    let C := (checkerboardSharpBornCompressedState c A H U S h v).submatrix e e
    (∫ W, ∑ q, frobeniusNormSq (checkerboardSpectatorCoefficient es C W q) ∂FrontierHaar.boundaryHaar es) ≤
      FrontierHaar.boundaryFactor es * B.trace.re ^ 2 := by
  intro B C
  obtain ⟨hPos, hTrace, _⟩ := checkerboardSharpBornCompressedState_properties c A H U S h v hv
  have hC : C.PosSemidef := hPos.submatrix e
  have hEq : C.trace = B.trace := (Matrix.trace_submatrix_equiv _ _).trans hTrace
  rw [← hEq]
  exact checkerboardSpectator_energy_integral_le_trace es C hC

private abbrev MixedParameter (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v

/-- At fixed tilt, the signed Wick term on a numbered compressed sharp
cavity has the product-spectator bound on the mixed Haar law. The
numbering must transport that law to the independent endpoint product
law; the coefficient bound retains the whitened positive trace needed
for radial integration. -/
theorem checkerboardSharpBornCompressedState_mixed_Wick_bound [NeZero p]
    {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k] (es : List (Endpoint D))
    (c : Cut G) (x : V) (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p)
    (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (e : I × FrontierHaar.BoundaryIndex es ≃
      SharpRemaining (c.fullDeletion x) (checkerboardSpectatorCut c x).selectedEndpoints v D p)
    (number : MixedParameter c x H D p → FrontierHaar.BoundarySample es)
    (hLaw : MeasurePreserving number (checkerboardMixedSpectatorHaarLaw c x H D p) (FrontierHaar.boundaryHaar es))
    (cov : I → ℝ) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (T : Matrix (I × FrontierHaar.BoundaryIndex es) (I × FrontierHaar.BoundaryIndex es) ℂ)
    (hc₀ : ∀ i, 0 ≤ cov i) (hc₁ : ∀ i, cov i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - cov i)) ≤ S) :
    let ν := checkerboardMixedSpectatorHaarLaw c x H D p
    let ρ := FrontierHaar.boundaryHaar es
    let B := (checkerboardSharpBornCompressedState (c.fullDeletion x) A H U
      (checkerboardSpectatorCut c x).selectedEndpoints h v).submatrix e e
    let A₀ := checkerboardWhitenedInput cov Δ
    let T' (W : FrontierHaar.BoundarySample es) (a : FrontierHaar.BoundaryDirection es) :=
      checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es T W a)
    let B' (W : FrontierHaar.BoundarySample es) (a : FrontierHaar.BoundaryDirection es) :=
      checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es B W a)
    let M (W : FrontierHaar.BoundarySample es) := ∑ a, ∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput (T' W a) g) *
        Matrix.tracelessPart (deletionRowOutput (B' W a) g)).trace ∂law (Fin k × I)
    Integrable (M ∘ number) ν ∧
      ‖∫ Q, M (number Q) ∂ν‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (∫ W, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es T W a) ∂ρ) *
            (Real.sqrt (FrontierHaar.boundaryFactor es) *
              (checkerboardWhitenedInput cov (partialTraceRight B)).trace.re))) := by
  intro ν ρ B A₀ T' B' M
  have hB : B.PosSemidef :=
    (checkerboardSharpBornCompressedState_properties (c.fullDeletion x) A H U _ h v hv).1.submatrix e
  obtain ⟨hInt, hBound⟩ := checkerboardSignedWick_ray_spectator_bound (k := k) es cov Δ hΔ htrace
    T B hB hc₀ hc₁ S hS
  change Integrable M ρ at hInt
  refine ⟨hLaw.integrable_comp_of_integrable hInt, ?_⟩
  have hMeas : AEStronglyMeasurable M (Measure.map number ν) := hLaw.map_eq.symm ▸ hInt.aestronglyMeasurable
  have hEq := integral_map hLaw.aemeasurable hMeas
  rw [hLaw.map_eq] at hEq
  rw [← hEq]
  exact hBound

end PEPSProofs.ReadoutBorn

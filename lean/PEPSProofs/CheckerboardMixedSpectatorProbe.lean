import PEPSProofs.CheckerboardMixedSpectatorNumbering
import Mathlib.MeasureTheory.Group.LIntegral
import QICLean.Algebra.PureStateExpectation

/-! Transport the actual Born-side spectator rotations to the numbered
probes. Moving a rotation from a cavity to a trace probe takes its
adjoint. -/

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierHaar (Endpoint BoundarySample boundaryHaar bathLift)

/-- Invert each of the independent numbered spectator unitaries. -/
def checkerboardBoundarySampleInv {D : ℕ} : (es : List (Endpoint D)) → BoundarySample es → BoundarySample es
  | [], u => u
  | _ :: es, u => (u.1⁻¹, checkerboardBoundarySampleInv es u.2)

private theorem probabilityInv_of_leftInvariant {X : Type*} [Group X] [MeasurableSpace X]
    [MeasurableMul₂ X] [MeasurableInv X] (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ.IsInvInvariant := by
  let ν := μ.inv
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  refine ⟨?_⟩
  change ν = μ
  ext S hS
  let f : X → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let F : X × X → ℝ≥0∞ := fun z ↦ f (z.1 * z.2)
  have hF : Measurable F :=
    (measurable_const.indicator hS).comp (measurable_fst.mul measurable_snd)
  have hLeft := lintegral_prod F (μ := ν) (ν := μ) hF.aemeasurable
  have hRight := lintegral_prod_symm F (μ := ν) (ν := μ) hF.aemeasurable
  simp only [F, lintegral_mul_left_eq_self, lintegral_const, measure_univ, mul_one] at hLeft
  simp only [F, lintegral_mul_right_eq_self, lintegral_const, measure_univ, mul_one] at hRight
  simpa only [f, lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ] using
    hRight.symm.trans hLeft

/-- The adjoint orientation has the same product Haar law. -/
theorem checkerboardBoundarySampleInv_measurePreserving {D : ℕ} (es : List (Endpoint D)) :
    MeasurePreserving (checkerboardBoundarySampleInv es) (boundaryHaar es) (boundaryHaar es) := by
  induction es with
  | nil => exact MeasurePreserving.id _
  | cons e es ih =>
    have : SecondCountableTopology (Matrix (Fin e.Dim) (Fin e.Dim) ℂ) :=
      inferInstanceAs (SecondCountableTopology (Fin e.Dim → Fin e.Dim → ℂ))
    have : SecondCountableTopology (unitaryGroup (Fin e.Dim) ℂ) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    have := probabilityInv_of_leftInvariant (unitaryHaar (Fin e.Dim))
    exact (Measure.measurePreserving_inv (unitaryHaar (Fin e.Dim))).prod ih

/-- Moving a conjugation from a cavity to its probe uses the adjoint
probe orientation required by the signed expectation. -/
theorem checkerboardTrace_move_conjugation {I : Type*} [Fintype I] (L B F : Matrix I I ℂ) :
    (L * B * Lᴴ * F).trace = (B * (Lᴴ * F * L)).trace := by
  calc
    _ = (L * (B * Lᴴ * F)).trace := by simp only [Matrix.mul_assoc]
    _ = ((B * Lᴴ * F) * L).trace := Matrix.trace_mul_comm ..
    _ = _ := by simp only [Matrix.mul_assoc]

section MatrixNumbering

variable {C P J K M : Type*} [Fintype C] [Fintype P] [Fintype J] [Fintype K] [Fintype M]
variable [DecidableEq P] [DecidableEq M]

private def liftedProbeNumbering (g : C ≃ (P × J) × M) (e : J ≃ K) : C ≃ P × (K × M) :=
  g.trans ((((Equiv.refl P).prodCongr e).prodCongr (Equiv.refl M)).trans (Equiv.prodAssoc P K M))

omit [Fintype C] [Fintype P] [Fintype J] [Fintype K] [Fintype M] in
private theorem liftedProbe_reindex (g : C ≃ (P × J) × M) (e : J ≃ K)
    (W : Matrix J J ℂ) :
    let u := liftedProbeNumbering g e
    let A := (((1 : Matrix P P ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    A.submatrix u.symm u.symm =
      (1 : Matrix P P ℂ) ⊗ₖ (W.submatrix e.symm e.symm ⊗ₖ (1 : Matrix M M ℂ)) := by
  intro u A
  apply Matrix.ext
  rintro ⟨p, i, r⟩ ⟨p', j, s⟩
  have h (v : P × (K × M)) : g (u.symm v) = ((v.1, e.symm v.2.1), v.2.2) := by
    simp [u, liftedProbeNumbering]
  change (((1 : Matrix P P ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix M M ℂ))
    (g (u.symm (p, i, r))) (g (u.symm (p', j, s))) = _
  rw [h, h]
  simp only [kroneckerMap_apply, submatrix_apply, mul_assoc]

private theorem reindex_adjoint_probe (e : C ≃ K) (U F : Matrix C C ℂ) :
    (Uᴴ * F * U).submatrix e.symm e.symm =
      (U.submatrix e.symm e.symm)ᴴ * F.submatrix e.symm e.symm * U.submatrix e.symm e.symm := by
  rw [← submatrix_mul_equiv _ U e.symm e.symm e.symm,
    ← submatrix_mul_equiv Uᴴ F e.symm e.symm e.symm, conjTranspose_submatrix]

omit [Fintype J] in
private theorem liftedProbe_conjugate (g : C ≃ (P × J) × M) (e : J ≃ K)
    (W : Matrix J J ℂ) (F : Matrix K K ℂ) :
    let u := liftedProbeNumbering g e
    let A := (((1 : Matrix P P ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    let B := (((1 : Matrix P P ℂ) ⊗ₖ F.submatrix e e) ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    let W' := W.submatrix e.symm e.symm
    (Aᴴ * B * A).submatrix u.symm u.symm =
      (1 : Matrix P P ℂ) ⊗ₖ ((W'ᴴ * F * W') ⊗ₖ (1 : Matrix M M ℂ)) := by
  intro u A B W'
  have hA : A.submatrix u.symm u.symm =
      (1 : Matrix P P ℂ) ⊗ₖ (W' ⊗ₖ (1 : Matrix M M ℂ)) := liftedProbe_reindex g e W
  have hB : B.submatrix u.symm u.symm =
      (1 : Matrix P P ℂ) ⊗ₖ (F ⊗ₖ (1 : Matrix M M ℂ)) := by
    rw [show B.submatrix u.symm u.symm = (1 : Matrix P P ℂ) ⊗ₖ
      (((F.submatrix e e).submatrix e.symm e.symm) ⊗ₖ (1 : Matrix M M ℂ)) from
        liftedProbe_reindex g e (F.submatrix e e)]
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [reindex_adjoint_probe, hA, hB]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mul_one]

omit [Fintype C] [Fintype J] [Fintype K] [Fintype M] in
private theorem ordinaryLift_reindex (g : C ≃ J × M) (e : J ≃ K) (W : Matrix J J ℂ) :
    let u := g.trans (e.prodCongr (Equiv.refl M))
    let A := (W ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    A.submatrix u.symm u.symm = W.submatrix e.symm e.symm ⊗ₖ (1 : Matrix M M ℂ) := by
  intro u A
  apply Matrix.ext
  rintro ⟨i, r⟩ ⟨j, s⟩
  have h (v : K × M) : g (u.symm v) = (e.symm v.1, v.2) := by simp [u, Prod.map]
  change (W ⊗ₖ (1 : Matrix M M ℂ)) (g (u.symm (i, r))) (g (u.symm (j, s))) = _
  simp only [h, kroneckerMap_apply, submatrix_apply]

omit [Fintype J] in
private theorem ordinaryLift_conjugate (g : C ≃ J × M) (e : J ≃ K)
    (W : Matrix J J ℂ) (F : Matrix K K ℂ) :
    let u := g.trans (e.prodCongr (Equiv.refl M))
    let A := (W ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    let B := (F.submatrix e e ⊗ₖ (1 : Matrix M M ℂ)).submatrix g g
    let W' := W.submatrix e.symm e.symm
    (Aᴴ * B * A).submatrix u.symm u.symm = (W'ᴴ * F * W') ⊗ₖ (1 : Matrix M M ℂ) := by
  intro u A B W'
  have hA : A.submatrix u.symm u.symm = W' ⊗ₖ (1 : Matrix M M ℂ) := ordinaryLift_reindex g e W
  have hB : B.submatrix u.symm u.symm = F ⊗ₖ (1 : Matrix M M ℂ) := by
    rw [show B.submatrix u.symm u.symm = (F.submatrix e e).submatrix e.symm e.symm ⊗ₖ
      (1 : Matrix M M ℂ) from ordinaryLift_reindex g e (F.submatrix e e)]
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [reindex_adjoint_probe, hA, hB]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mul_one]

end MatrixNumbering

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

/-- Numbering the adjoint of the actual mixed Haar draw preserves the
same independent boundary law. -/
theorem checkerboardMixedHaarAdjointNumbering_measurePreserving [NeZero D]
    (c : Cut G) (x : V) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    MeasurePreserving
      (checkerboardBoundarySampleInv (checkerboardMixedHaarList c x H hD hp) ∘
        checkerboardMixedHaarNumbering c x H hD hp)
      (checkerboardMixedSpectatorHaarLaw c x H D p)
      (boundaryHaar (checkerboardMixedHaarList c x H hD hp)) :=
  (checkerboardBoundarySampleInv_measurePreserving _).comp
    (checkerboardMixedHaarNumbering_measurePreserving c x H hD hp)

private abbrev ParentSpectator (c : Cut G) (x : V) (v : ChildSpectator c x) :=
  c.beforeDeletion (c.fullDeletion x) x rfl v.val

local instance (c : Cut G) (x : V) (v : ChildSpectator c x) :
    Fintype (c.MovedAt (c.fullDeletion x) x rfl v.val → Fin D) := Fintype.ofFinite _

set_option maxHeartbeats 1200000 in
/-- At a sharp spectator, moving the actual Born-side rotation onto a
lifted probe acts by the adjoint numbered virtual unitary. The physical
copy and the fresh labels between this endpoint and the root remain identity. -/
theorem checkerboardMixedSpectatorPair_sharp_numbered_probe [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hD : 1 < D) (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (hw : v.val.val ∈ c.selectedEndpoints)
    (b : checkerboardMixedSpectatorUnitary c x H D p v =
      ↥(unitaryGroup (c.ExposedAt (ParentSpectator c x v) → Fin D) ℂ))
    (Q : checkerboardMixedSpectatorUnitary c x H D p v) :
    let d := c.fullDeletion x
    let E := checkerboardSharpHaarEndpointAt c hD ⟨ParentSpectator c x v, hw⟩
    let e := checkerboardSharpEndpointNumbering c hD ⟨ParentSpectator c x v, hw⟩
    let g := c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val
    let u := liftedProbeNumbering g e
    let W := checkerboardUnitaryNumbering e (cast b Q)
    let A := (checkerboardMixedSpectatorPair c x hx H h v Q).2.val
    let M := (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ)
    ∀ j,
      let F := bathLift E.bath (E.observable j)
      let B := c.spectatorLift d x hx rfl v.val ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ F.submatrix e e)
      (Aᴴ * B * A).submatrix u.symm u.symm =
        (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (E.rotated j W⁻¹ ⊗ₖ M) := by
  classical
  intro d E e g u W A M j F B
  let A₀ := c.spectatorLift d x hx rfl v.val ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (cast b Q).val)
  have hA : A = A₀ := checkerboardMixedSpectatorPair_sharp_born_lift c x hx H h v hv b Q
  have hReindex := liftedProbe_conjugate g e (cast b Q).val F
  have hProbe : E.rotated j W⁻¹ = W.valᴴ * F * W.val := by
    change W.valᴴ * F * (W.valᴴ)ᴴ = _
    rw [conjTranspose_conjTranspose]
  calc
    _ = (A₀ᴴ * B * A₀).submatrix u.symm u.symm :=
      congrArg (fun A ↦ (Aᴴ * B * A).submatrix u.symm u.symm) hA
    _ = _ := hReindex.trans (congrArg (fun X ↦ (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (X ⊗ₖ M)) hProbe.symm)

set_option maxHeartbeats 1050000 in
/-- At an ordinary spectator, moving the actual Born-side rotation to
the selected probe uses the adjoint of the numbered full row unitary
and is the identity on the fresh root labels. -/
theorem checkerboardMixedSpectatorPair_ordinary_numbered_probe [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hp : 2 ≤ p) (v : ChildSpectator c x) (hv : v.val.val ∉ H)
    (hw : v.val.val ∈ c.selectedEndpoints)
    (b : checkerboardMixedSpectatorUnitary c x H D p v =
      ↥(unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ))
    (Q : checkerboardMixedSpectatorUnitary c x H D p v) :
    let d := c.fullDeletion x
    let E := c.cutHaarEndpointAt D p hp ⟨ParentSpectator c x v, hw⟩
    let e := c.endpointNumberingAt D p hp ⟨ParentSpectator c x v, hw⟩
    let g := c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val
    let u := g.trans (e.prodCongr (Equiv.refl (c.MovedAt d x rfl v.val → Fin D)))
    let W := checkerboardUnitaryNumbering e (cast b Q)
    let A := (checkerboardMixedSpectatorPair c x hx H h v Q).2.val
    let M := (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ)
    ∀ j,
      let F := bathLift E.bath (E.observable j)
      let B := c.spectatorLift d x hx rfl v.val (F.submatrix e e)
      (Aᴴ * B * A).submatrix u.symm u.symm = E.rotated j W⁻¹ ⊗ₖ M := by
  classical
  intro d E e g u W A M j F B
  let A₀ := c.spectatorLift d x hx rfl v.val (cast b Q).val
  have hA : A = A₀ := checkerboardMixedSpectatorPair_ordinary_born_lift c x hx H h v hv b Q
  have hReindex := ordinaryLift_conjugate g e (cast b Q).val F
  have hProbe : E.rotated j W⁻¹ = W.valᴴ * F * W.val := by
    change W.valᴴ * F * (W.valᴴ)ᴴ = _
    rw [conjTranspose_conjTranspose]
  calc
    _ = (A₀ᴴ * B * A₀).submatrix u.symm u.symm :=
      congrArg (fun A ↦ (Aᴴ * B * A).submatrix u.symm u.symm) hA
    _ = _ := hReindex.trans (congrArg (fun X ↦ X ⊗ₖ M) hProbe.symm)

set_option maxHeartbeats 1400000 in
/-- The actual mixed rotation of the Born cavity can be moved onto any
tensor-product spectator probe, leaving the exterior probe unchanged. -/
theorem checkerboardMixedRotatedBorn_probe_trace (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U})
    (O : (v : ChildSpectator c x) →
      Matrix ((c.fullDeletion x).EndpointRows v.val D p) ((c.fullDeletion x).EndpointRows v.val D p) ℂ)
    (F : Matrix ((c.fullDeletion x).ExteriorLabels (checkerboardSpectatorCut c x).selectedEndpoints D)
      ((c.fullDeletion x).ExteriorLabels (checkerboardSpectatorCut c x).selectedEndpoints D) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    let B := d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S
    let L (v : ChildSpectator c x) := (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val
    let P := d.familyMatrix S O
    let P' := d.familyMatrix S (fun v ↦ (L v)ᴴ * O v * L v)
    (M.2 U * (P ⊗ₖ F)).trace = (B * (P' ⊗ₖ F)).trace := by
  classical
  intro d S M B L P P'
  let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
  let Λ := d.familyMatrix S L ⊗ₖ J
  change (Λ * B * Λᴴ * (P ⊗ₖ F)).trace = _
  have hProbe : Λᴴ * (P ⊗ₖ F) * Λ = P' ⊗ₖ F := by
    simp only [Λ, J, P, P', conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      one_mul, mul_one, d.familyMatrix_conjTranspose, d.familyMatrix_mul]
  rw [checkerboardTrace_move_conjugation, hProbe]

private theorem coefficient_congr_of_product_trace {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J]
    [DecidableEq K] (A B : Matrix (J × K) (J × K) ℂ) (P P' : Matrix J J ℂ)
    (h : ∀ F : Matrix K K ℂ, (A * (P ⊗ₖ F)).trace = (B * (P' ⊗ₖ F)).trace) :
    partialTraceLeft (A * (P ⊗ₖ (1 : Matrix K K ℂ))) =
      partialTraceLeft (B * (P' ⊗ₖ (1 : Matrix K K ℂ))) := by
  apply Matrix.eq_of_forall_trace_mul_eq
  intro F
  rw [trace_partialTraceLeft_mul, trace_partialTraceLeft_mul,
    mul_assoc A, mul_assoc B, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simpa only [mul_one, one_mul] using h F

/-- At a fixed Gaussian draw, every retained exterior coefficient of
the actual rotated Born cavity equals the coefficient read with the
adjoint-rotated spectator product on the original cavity. -/
theorem checkerboardMixedRotatedBorn_probe_coefficient (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U})
    (O : (v : ChildSpectator c x) →
      Matrix ((c.fullDeletion x).EndpointRows v.val D p) ((c.fullDeletion x).EndpointRows v.val D p) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    let B := d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S
    let L (v : ChildSpectator c x) := (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val
    let P := d.familyMatrix S O
    let P' := d.familyMatrix S (fun v ↦ (L v)ᴴ * O v * L v)
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    partialTraceLeft (M.2 U * (P ⊗ₖ J)) = partialTraceLeft (B * (P' ⊗ₖ J)) := by
  classical
  intro d S M B L P P' J
  exact coefficient_congr_of_product_trace (M.2 U) B P P'
    (checkerboardMixedRotatedBorn_probe_trace c x hx H h Q z U O)

private abbrev OldFamilyRows (c : Cut G) (x : V) (D p : ℕ) :=
  (v : ChildSpectator c x) → c.EndpointRows (ParentSpectator c x v) D p

private abbrev OtherGroupedLabels (c : Cut G) (x : V) (D : ℕ) :=
  (c.fullDeletion x).ExteriorLabels (checkerboardSpectatorCut c x).selectedEndpoints D

local instance (c : Cut G) (x : V) : DecidableEq (checkerboardSpectatorMovedLabels c x D) :=
  Classical.decEq _

/-- Keep the newly exposed legs at spectator vertices alongside the
other exterior labels, rather than including them in the rotated register. -/
def checkerboardBornMovedChart (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p ≃
      OldFamilyRows c x D p × (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D) := by
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let O (v : ChildSpectator c x) := c.EndpointRows (ParentSpectator c x v) D p
  let M (v : ChildSpectator c x) := c.MovedAt d x rfl v.val → Fin D
  let eLocal (v : ChildSpectator c x) := c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val
  let ePair : ((v : ChildSpectator c x) → O v × M v) ≃
      OldFamilyRows c x D p × checkerboardSpectatorMovedLabels c x D :=
    ⟨fun f ↦ (fun v ↦ (f v).1, fun v ↦ (f v).2), fun q v ↦ (q.1 v, q.2 v),
      fun f ↦ funext (fun v ↦ Prod.eta (f v)), fun _ ↦ rfl⟩
  let e := (Equiv.piCongrRight eLocal).trans ePair
  exact (e.prodCongr (Equiv.refl (OtherGroupedLabels c x D))).trans
    (Equiv.prodAssoc (OldFamilyRows c x D p) (checkerboardSpectatorMovedLabels c x D)
      (OtherGroupedLabels c x D))

private def oldBornFamilyMatrix (c : Cut G) (x : V)
    (W : (v : ChildSpectator c x) →
      Matrix (c.EndpointRows (ParentSpectator c x v) D p) (c.EndpointRows (ParentSpectator c x v) D p) ℂ) :
    Matrix (OldFamilyRows c x D p) (OldFamilyRows c x D p) ℂ :=
  Matrix.of fun a b ↦ ∏ v, W v (a v) (b v)

set_option maxHeartbeats 1000000 in
/-- Every lifted parent row action is an exact tensor product of its
original family action with identity on all moved and exterior labels. -/
theorem checkerboardBornMovedChart_lift (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (W : (v : ChildSpectator c x) →
      Matrix (c.EndpointRows (ParentSpectator c x v) D p) (c.EndpointRows (ParentSpectator c x v) D p) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardBornMovedChart c x hx D p
    let L := d.familyMatrix S (fun v ↦ c.spectatorLift d x hx rfl v.val (W v))
    let J := (1 : Matrix (OtherGroupedLabels c x D) (OtherGroupedLabels c x D) ℂ)
    (L ⊗ₖ J).submatrix e.symm e.symm =
      oldBornFamilyMatrix c x W ⊗ₖ (1 : Matrix
        (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D)
        (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D) ℂ) := by
  classical
  intro d S e L J
  apply Matrix.ext
  intro a b
  have hMoved (a : OldFamilyRows c x D p ×
      (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D)) (v : ChildSpectator c x) :
      c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val ((e.symm a).1 v) =
        (a.1 v, a.2.1 v) := by
    change (c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val)
      ((c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val).symm (a.1 v, a.2.1 v)) = _
    exact Equiv.apply_symm_apply _ _
  have hEntry (v : ChildSpectator c x) :
      c.spectatorLift d x hx rfl v.val (W v) ((e.symm a).1 v) ((e.symm b).1 v) =
        W v (a.1 v) (b.1 v) *
          (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ)
            (a.2.1 v) (b.2.1 v) := by
    change (W v ⊗ₖ (1 : Matrix (c.MovedAt d x rfl v.val → Fin D)
      (c.MovedAt d x rfl v.val → Fin D) ℂ))
        (c.spectatorChildRows d x hx rfl v.val ((e.symm a).1 v))
        (c.spectatorChildRows d x hx rfl v.val ((e.symm b).1 v)) = _
    rw [hMoved a v, hMoved b v, Matrix.kroneckerMap_apply]
  change (∏ v : ChildSpectator c x,
      c.spectatorLift d x hx rfl v.val (W v) ((e.symm a).1 v) ((e.symm b).1 v)) *
        J a.2.2 b.2.2 =
      (∏ v : ChildSpectator c x, W v (a.1 v) (b.1 v)) *
        (1 : Matrix (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D)
          (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D) ℂ) a.2 b.2
  simp_rw [hEntry]
  rw [Finset.prod_mul_distrib]
  let I := (1 : Matrix (checkerboardSpectatorMovedLabels c x D) (checkerboardSpectatorMovedLabels c x D) ℂ)
  have hId : (∏ v : ChildSpectator c x,
      (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ) (a.2.1 v) (b.2.1 v)) =
      I a.2.1 b.2.1 := by
    by_cases he : a.2.1 = b.2.1
    · have hV (v : ChildSpectator c x) : a.2.1 v = b.2.1 v := congrFun he v
      simp [I, Matrix.one_apply, hV, he]
    · have hne : ∃ v, a.2.1 v ≠ b.2.1 v := by
        by_contra! h
        exact he (funext h)
      obtain ⟨v, hv⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])]
      simp [I, he]
  have hProduct : I a.2.1 b.2.1 * J a.2.2 b.2.2 =
      (1 : Matrix (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D)
        (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D) ℂ) a.2 b.2 := by
    change (I ⊗ₖ J) a.2 b.2 = _
    simp only [I, J, Matrix.one_kronecker_one]
  rw [hId, mul_assoc, hProduct]

local instance (c : Cut G) (x : V) : Fintype (OldFamilyRows c x D p) := by
  classical
  exact Pi.instFintype

local instance (c : Cut G) (x : V) : Fintype (checkerboardSpectatorMovedLabels c x D) := by
  classical
  exact Pi.instFintype

def mixedBornOldRow (c : Cut G) (x : V) (H : Finset V) (v : ChildSpectator c x)
    (Q : checkerboardMixedSpectatorUnitary c x H D p v) :
    Matrix (c.EndpointRows (ParentSpectator c x v) D p) (c.EndpointRows (ParentSpectator c x v) D p) ℂ := by
  classical
  by_cases hv : v.val.val ∈ H
  · let b := (checkerboardMixedSpectatorMarginal_sharp c x H D p v hv).choose
    exact (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (cast b Q).val
  · let b := (checkerboardMixedSpectatorMarginal_ordinary c x H D p v hv).choose
    exact (cast b Q).val

private theorem mixedBornOldRow_lift (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x) (Q : checkerboardMixedSpectatorUnitary c x H D p v) :
    (checkerboardMixedSpectatorPair c x hx H h v Q).2.val =
      c.spectatorLift (c.fullDeletion x) x hx rfl v.val (mixedBornOldRow c x H v Q) := by
  classical
  unfold mixedBornOldRow
  split
  · rename_i hv
    exact checkerboardMixedSpectatorPair_sharp_born_lift c x hx H h v hv
      (checkerboardMixedSpectatorMarginal_sharp c x H D p v hv).choose Q
  · rename_i hv
    exact checkerboardMixedSpectatorPair_ordinary_born_lift c x hx H h v hv
      (checkerboardMixedSpectatorMarginal_ordinary c x H D p v hv).choose Q

set_option maxHeartbeats 1650000 in
/-- On the actual mixed rotated Born cavity, every newly exposed leg
at a spectator belongs to the untouched factor. This holds jointly
for all drawn spectator unitaries and all actual cavity matrices. -/
theorem checkerboardMixedRotatedBorn_moved_chart (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardBornMovedChart c x hx D p
    let B := (d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S).submatrix e.symm e.symm
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    let L := oldBornFamilyMatrix c x (fun v ↦ mixedBornOldRow c x H v (Q v)) ⊗ₖ (1 : Matrix
      (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D)
      (checkerboardSpectatorMovedLabels c x D × OtherGroupedLabels c x D) ℂ)
    (M.2 U).submatrix e.symm e.symm = L * B * Lᴴ := by
  classical
  intro d S e B M L
  let D₀ := d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S
  let J := (1 : Matrix (OtherGroupedLabels c x D) (OtherGroupedLabels c x D) ℂ)
  let R (v : ChildSpectator c x) := (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val
  let Λ := d.familyMatrix S R ⊗ₖ J
  have hR : R = fun v ↦ c.spectatorLift d x hx rfl v.val (mixedBornOldRow c x H v (Q v)) :=
    funext fun v ↦ mixedBornOldRow_lift c x hx H h v (Q v)
  have hL : Λ.submatrix e.symm e.symm = L := by
    rw [show Λ = d.familyMatrix S (fun v ↦ c.spectatorLift d x hx rfl v.val (mixedBornOldRow c x H v (Q v))) ⊗ₖ J
      from congrArg (fun R ↦ d.familyMatrix S R ⊗ₖ J) hR]
    exact checkerboardBornMovedChart_lift c x hx (fun v ↦ mixedBornOldRow c x H v (Q v))
  have hM : M.2 U = Λ * D₀ * Λᴴ := rfl
  rw [hM, ← submatrix_mul_equiv _ Λᴴ e.symm e.symm e.symm,
    ← submatrix_mul_equiv Λ D₀ e.symm e.symm e.symm, ← conjTranspose_submatrix, hL]

end PEPSProofs.ReadoutBorn

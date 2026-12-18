import PEPSProofs.ReadoutDeletionEightDimerBoundaryRegisters

/-! The independent Gaussian endpoint tensors, in the same native
bond labels but with the fully closed legs attached to the physical
rows. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

abbrev EndpointClosedConfig (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :=
  P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S) → Fin D

abbrev EndpointOpenConfig (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :=
  P.RestrictedEndpointBoundary i (fun e ↦ e ∉ S) → Fin D

abbrev EndpointPhysical (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :=
  Fin 2 × P.EndpointClosedConfig i S D

local instance endpointClosedFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) : Fintype (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)) :=
  Subtype.fintype _

local instance endpointOpenFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) : Fintype (P.RestrictedEndpointBoundary i (fun e ↦ e ∉ S)) :=
  Subtype.fintype _

local instance endpointOpenConfigFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) : Fintype (P.EndpointOpenConfig i S D) := by
  let _ := endpointOpenFintype P i S
  let _ : DecidableEq (P.RestrictedEndpointBoundary i (fun e ↦ e ∉ S)) := Classical.decEq _
  exact Pi.instFintype

local instance endpointClosedConfigFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) : Fintype (P.EndpointClosedConfig i S D) := by
  let _ := endpointClosedFintype P i S
  let _ : DecidableEq (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)) := Classical.decEq _
  exact Pi.instFintype

local instance endpointGaussianFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    Fintype (P.EndpointOpenConfig i S D × (P.EndpointPhysical i S D × Fin D)) := instFintypeProd _ _

/-- Split one endpoint's full exterior register into its actual
closed and open labels. -/
def splitEndpoint (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    SeedExteriorRegister P.sites (P.vertex i) D ≃
      P.EndpointClosedConfig i S D × P.EndpointOpenConfig i S D :=
  Equiv.piEquivPiSubtypeProd (fun e : SeedBoundaryAt P.sites (P.vertex i) ↦ e.val ∈ S) (fun _ ↦ Fin D)

private def regroupEndpointLabels (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    SeedExteriorRegister P.sites (P.vertex i) D × (Fin 2 × Fin D) ≃
      P.EndpointOpenConfig i S D × (P.EndpointPhysical i S D × Fin D) where
  toFun x :=
    let c := P.splitEndpoint i S D x.1
    (c.2, (x.2.1, c.1), x.2.2)
  invFun y := ((P.splitEndpoint i S D).symm (y.2.1.2, y.1), y.2.1.1, y.2.2)
  left_inv x := by simp
  right_inv y := by simp

private def regroupEndpointGaussian (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    EuclideanSpace ℂ (SeedExteriorRegister P.sites (P.vertex i) D × (Fin 2 × Fin D)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℂ (P.EndpointOpenConfig i S D × (P.EndpointPhysical i S D × Fin D)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (P.regroupEndpointLabels i S D)

/-- Use the prescribed site draw and no new degrees of freedom when
regrouping an endpoint's Gaussian tensor. -/
def dimerEndpointGaussian (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ)
    (x : gaussianGraphSiteSample G D 2 (P.vertex i).val) :
    EuclideanSpace ℂ (P.EndpointOpenConfig i S D × (P.EndpointPhysical i S D × Fin D)) :=
  P.regroupEndpointGaussian i S D (seedPathLocalGaussian P.sites (P.vertex i) (P.localLabels i D) x)

theorem dimerEndpointGaussian_measurePreserving (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    MeasurePreserving (P.dimerEndpointGaussian i S D)
      (gaussianGraphSiteLaw G D 2 (P.vertex i).val) (stdGaussian _) := by
  have h : MeasurePreserving (P.regroupEndpointGaussian i S D) (stdGaussian _) (stdGaussian _) :=
    ⟨(P.regroupEndpointGaussian i S D).continuous.measurable, stdGaussian_map _⟩
  exact h.comp (seedPathLocalGaussian_measurePreserving P.sites (P.vertex i) (P.localLabels i D))

/-- The actual site coefficient reads the same boundary labels and
one shared virtual label in the regrouped Gaussian tensor. -/
theorem dimerEndpointGaussian_cutCoordinate (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) (x : gaussianGraphSamples G D 2) (s : Fin 2)
    (k : P.inside.InternalEdge → Fin D) (b : P.outside.BoundaryEdge → Fin D) :
    let e := P.splitEndpoint i S D (fun a ↦ b a.val)
    gaussianGraphRows x (P.vertex i).val s (P.inside.cutAtSite (P.vertex i) k (b ∘ (seedBoundaryEquiv P.sites).symm)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (P.dimerEndpointGaussian i S D (x (P.vertex i).val))
        (e.2, (s, e.1), P.bondLabels D k) := by
  intro e
  rw [seedPathLocalGaussian_cutCoordinate P.sites (P.vertex i) (P.localLabels i D),
    P.localLabels_apply_global]
  congr 1
  simp only [dimerEndpointGaussian, regroupEndpointGaussian, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  change _ = seedPathLocalGaussian P.sites (P.vertex i) (P.localLabels i D) (x (P.vertex i).val)
    ((P.regroupEndpointLabels i S D).symm (e.2, (s, e.1), P.bondLabels D k))
  exact congrArg _ ((P.regroupEndpointLabels i S D).symm_apply_apply _).symm

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

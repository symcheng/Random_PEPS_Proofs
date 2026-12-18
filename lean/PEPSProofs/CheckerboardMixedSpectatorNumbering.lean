import PEPSProofs.CheckerboardSharpSpectatorProduct

/-! Exact product Haar numbering for the mixed spectator law. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (haarListOfFn)
open FrontierHaar (Endpoint BoundarySample boundaryHaar)

variable {D : ℕ}

/-- Place the numbered endpoint unitaries in the same order as the
nested boundary Haar sample. -/
def checkerboardBoundarySampleOfFn : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → unitaryGroup (Fin (es i).Dim) ℂ) → BoundarySample (haarListOfFn es)
  | 0, _, _ => ()
  | n + 1, es, w => (w 0, checkerboardBoundarySampleOfFn (fun i : Fin n ↦ es i.succ) (fun i ↦ w i.succ))

/-- The independent product measure is preserved when rewriting a
finite family of numbered Haar unitaries as the boundary product. -/
theorem checkerboardBoundarySampleOfFn_measurePreserving {n : ℕ} (es : Fin n → Endpoint D) :
    MeasurePreserving (checkerboardBoundarySampleOfFn es)
      (Measure.pi fun i ↦ unitaryHaar (Fin (es i).Dim)) (boundaryHaar (haarListOfFn es)) := by
  induction n with
  | zero =>
    exact measurePreserving_pi_empty (fun i ↦ unitaryHaar (Fin (es i).Dim))
  | succ n ih =>
    let μ (i : Fin (n + 1)) := unitaryHaar (Fin (es i).Dim)
    have hSplit := measurePreserving_piFinSuccAbove μ 0
    have h := (MeasurePreserving.id (μ 0)).prod (ih (fun i ↦ es i.succ))
    exact h.comp hSplit

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private def parentEndpoint (c : Cut G) (x : V) (v : ChildSpectator c x) :
    c.AugmentedSite c.selectedEndpoints := by
  refine ⟨c.beforeDeletion (c.fullDeletion x) x rfl v.val, ?_⟩
  have hv : v.val.val ∈ c.selectedEndpoints.erase x := by
    rw [← checkerboardSpectatorCut_endpoints c x]
    exact v.property
  exact Finset.mem_of_mem_erase hv

/-- Use the physically compressed endpoint at a measured spectator and
the full physical row endpoint at an unmeasured one. -/
def checkerboardMixedHaarEndpointAt (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) : Endpoint D :=
  if v.val.val ∈ H then checkerboardSharpHaarEndpointAt c hD (parentEndpoint c x v)
  else c.cutHaarEndpointAt D p hp (parentEndpoint c x v)

/-- A row numbering of one native mixed endpoint together with the
proof that its Haar law maps to the numbered endpoint Haar law. -/
def CheckerboardEndpointHaarNumbering (c : Cut G) (x : V) (H : Finset V) (v : ChildSpectator c x)
    (E : Endpoint D) (p : ℕ) :=
  {f : checkerboardMixedSpectatorUnitary c x H D p v → unitaryGroup (Fin E.Dim) ℂ //
    MeasurePreserving f (checkerboardMixedSpectatorMarginal c x H D p v) (unitaryHaar (Fin E.Dim))}

/-- The native-to-numbered endpoint map together with its individual
Haar-law proof. In each branch the map is the row reindexing of the
corresponding native unitary. -/
def checkerboardMixedHaarEndpointNumbering (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) :
    CheckerboardEndpointHaarNumbering c x H v (checkerboardMixedHaarEndpointAt c x H hD hp v) p := by
  classical
  let w := parentEndpoint c x v
  by_cases hv : v.val.val ∈ H
  · have hDef : checkerboardMixedHaarEndpointAt c x H hD hp v = checkerboardSharpHaarEndpointAt c hD w :=
      ite_eq_left hv
    rw [hDef]
    have hE := checkerboardMixedSpectatorMarginal_sharp c x H D p v hv
    exact ⟨_, (checkerboardSharpEndpointNumbering_measurePreserving c hD w).comp hE.choose_spec⟩
  · have hDef : checkerboardMixedHaarEndpointAt c x H hD hp v = c.cutHaarEndpointAt D p hp w :=
      ite_eq_right hv
    rw [hDef]
    have hE := checkerboardMixedSpectatorMarginal_ordinary c x H D p v hv
    exact ⟨_, (checkerboardUnitaryNumbering_measurePreserving (c.endpointNumberingAt D p hp w)).comp hE.choose_spec⟩

private def endpointOrder (c : Cut G) (x : V) : Fin (Fintype.card (ChildSpectator c x)) ≃ ChildSpectator c x :=
  (Fintype.equivFin _).symm

private abbrev endpointFamily (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) : Fin (Fintype.card (ChildSpectator c x)) → Endpoint D :=
  checkerboardMixedHaarEndpointAt c x H hD hp ∘ endpointOrder c x

/-- The independent endpoint list of the actual mixed spectator law. -/
def checkerboardMixedHaarList (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) : List (Endpoint D) :=
  haarListOfFn (endpointFamily c x H hD hp)

/-- Number each native mixed Haar row group and assemble the endpoint
unitaries into the corresponding boundary Haar sample. -/
def checkerboardMixedHaarNumbering (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v) :
    BoundarySample (checkerboardMixedHaarList c x H hD hp) :=
  checkerboardBoundarySampleOfFn (endpointFamily c x H hD hp) fun i ↦
    (checkerboardMixedHaarEndpointNumbering c x H hD hp (endpointOrder c x i)).val (Q (endpointOrder c x i))

/-- The numbered native mixed spectator draw has exactly the product of
the measured and unmeasured endpoint Haar laws. -/
theorem checkerboardMixedHaarNumbering_measurePreserving (c : Cut G) (x : V) (H : Finset V)
    [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) :
    MeasurePreserving (checkerboardMixedHaarNumbering c x H hD hp)
      (checkerboardMixedSpectatorHaarLaw c x H D p)
      (boundaryHaar (checkerboardMixedHaarList c x H hD hp)) := by
  let μ := checkerboardMixedSpectatorMarginal c x H D p
  let ρ (v : ChildSpectator c x) := unitaryHaar (Fin (checkerboardMixedHaarEndpointAt c x H hD hp v).Dim)
  have hPi := measurePreserving_pi μ ρ (fun v ↦ (checkerboardMixedHaarEndpointNumbering c x H hD hp v).property)
  have hOrder := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft _ (endpointOrder c x))
    (measurePreserving_piCongrLeft ρ (endpointOrder c x))
  have hNested := checkerboardBoundarySampleOfFn_measurePreserving (endpointFamily c x H hD hp)
  rw [checkerboardMixedSpectatorHaarLaw_eq_pi]
  exact hNested.comp (hOrder.comp hPi)

/-- The fixed-tilt Wick bound on the actual mixed Haar probability,
with the endpoint measure transport supplied by the native numbering. -/
theorem checkerboardNumberedMixedHaar_Wick_bound [NeZero D] [NeZero p]
    {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k]
    (c : Cut G) (x : V) (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (e : I × FrontierHaar.BoundaryIndex (checkerboardMixedHaarList c x H hD hp) ≃
      (((c.fullDeletion x).BoundaryEdge → Fin D) × ({w : ChildSpectator c x // w ≠ v} → Fin p)))
    (cov : I → ℝ) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (T : Matrix (I × FrontierHaar.BoundaryIndex (checkerboardMixedHaarList c x H hD hp))
      (I × FrontierHaar.BoundaryIndex (checkerboardMixedHaarList c x H hD hp)) ℂ)
    (hc₀ : ∀ i, 0 ≤ cov i) (hc₁ : ∀ i, cov i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - cov i)) ≤ S) :
    let es := checkerboardMixedHaarList c x H hD hp
    let number := checkerboardMixedHaarNumbering c x H hD hp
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
              (checkerboardWhitenedInput cov (partialTraceRight B)).trace.re))) :=
  checkerboardSharpBornCompressedState_mixed_Wick_bound (k := k) (checkerboardMixedHaarList c x H hD hp)
    c x A H U h v hv e (checkerboardMixedHaarNumbering c x H hD hp)
    (checkerboardMixedHaarNumbering_measurePreserving c x H hD hp) cov Δ hΔ htrace T hc₀ hc₁ S hS

end PEPSProofs.ReadoutBorn

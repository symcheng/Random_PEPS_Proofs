import PEPSProofs.GaugeGroupingEndpointSiteEvaluation
import PEPSProofs.GaugeGroupingPhysicalStripImplementation

/-! Read both endpoint orientations at the distinct centers of the actual native gate strips. -/

open TNLean.PEPS ManyBody Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- Reverse the physical word's site order when its virtual orientation is reversed. -/
def reverseEndpointCenters {S : Type*} {n : ℕ} (centers : Fin n ↪ S) : Fin n ↪ S :=
  ⟨fun j ↦ centers j.rev, fun i j h ↦ by simpa only [Fin.rev_rev] using congrArg Fin.rev (centers.injective h)⟩

theorem reverseEndpointCenters_range {S : Type*} {n : ℕ} (centers : Fin n ↪ S) :
    Set.range (reverseEndpointCenters centers) = Set.range centers := by
  ext v
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.rev,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j.rev,(congrArg centers (Fin.rev_rev j)).trans hj⟩

/-- Spatial reversal and gate transposition commute with selecting actual physical coefficients. -/
theorem physicalWordAtSites_reverse {S : Type*} {p d n : ℕ} [NeZero p]
    (g : Fin n → PhysicalGateTileInstruction p d) (centers : Fin n ↪ S) (σ : S → Fin p) :
    physicalWordAtSites (reversePhysicalGateWord g) centers σ =
      (physicalWordAtSites g (reverseEndpointCenters centers) σ)ᵀ := by
  classical
  unfold physicalWordAtSites
  have he (v : S) : v ∈ Set.range (reverseEndpointCenters centers) ↔ v ∈ Set.range centers := by
    rw [reverseEndpointCenters_range]
  have hlabels : ((σ ∘ reverseEndpointCenters centers) ∘ Fin.rev) = σ ∘ centers := by
    funext j
    change σ (centers j.rev.rev) = σ (centers j)
    rw [Fin.rev_rev]
  by_cases hs : ∀ v, v ∉ Set.range centers → σ v = 0
  · have hr : ∀ v, v ∉ Set.range (reverseEndpointCenters centers) → σ v = 0 :=
      fun v hv ↦ hs v (fun hh ↦ hv ((he v).mpr hh))
    rw [ite_eq_left hs, ite_eq_left hr, ← hlabels,
      gateStripProduct_reversePhysicalGateWord]
  · have hr : ¬ (∀ v, v ∉ Set.range (reverseEndpointCenters centers) → σ v = 0) :=
      fun hr ↦ hs (fun v hv ↦ hr v (fun hh ↦ hv ((he v).mp hh)))
    rw [ite_eq_right hs, ite_eq_right hr, Matrix.transpose_zero]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- All physical indices of the word are read at distinct native sites. -/
def physicalGateCenters {p d k : ℕ} (hL : 8 ≤ L) {a b : ℕ}
    (hx : a+6*k < L) (hy : b+7 ≤ L) (g : Fin k → PhysicalGateTileInstruction p d) :
    Fin k ↪ {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*k) 7} :=
  ⟨nativePhysicalGateStripCenter hL hx hy g, nativePhysicalGateStripCenter_injective hL hx hy g⟩

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The native strip selects a gate word at its actual centers. -/
theorem nativePhysicalStripEffective_eq_physicalWordAtSites {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a+6*k < L) (hy : b+7 ≤ L)
    (g : Fin k → PhysicalGateTileInstruction p d)
    (σ : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*k) 7} → Fin p) :
    nativePhysicalStripEffective hL hx hy g σ = physicalWordAtSites g (physicalGateCenters hL hx hy g) σ := by
  classical
  unfold nativePhysicalStripEffective physicalWordAtSites
  have he : (∀ v, (∀ j, v ≠ nativePhysicalGateStripCenter hL hx hy g j) → σ v = 0) ↔
      ∀ v ∉ Set.range (physicalGateCenters hL hx hy g), σ v = 0 := by
    constructor
    · intro h v hv
      exact h v (fun j hj ↦ hv ⟨j,hj.symm⟩)
    · intro h v hv
      exact h v (fun ⟨j,hj⟩ ↦ hv j hj.symm)
  by_cases h : ∀ v, v ∉ Set.range (physicalGateCenters hL hx hy g) → σ v = 0
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun hh ↦ h (he.mp hh)), ite_eq_right h]


/-- The native strip implementation also accepts any positive word length. -/
theorem insertedTrackImplementation_nativePhysicalStrip_pos {p d k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (ha : 0 < a) (hk : 0 < k) (hx : a+6*k < L) (hy : b+7 ≤ L)
    (g : Fin k → PhysicalGateTileInstruction p d) (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (σ : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*k) 7} → Fin p)
    (hA : ∀ v ∈ torusContiguousRectangle a b (6*k) 7, A v = nativePhysicalGateStripTensor hL a b g v)
    (hK : ∀ e : Edge (torusGraph L L), e.1.1 ∈ torusContiguousRectangle a b (6*k) 7 →
      e.1.2 ∈ torusContiguousRectangle a b (6*k) 7 → K e = 1) :
    InsertedTrackImplementation ha (show 0 < 6*k by omega) hx hy K A σ
      (nativePhysicalStripEffective hL hx hy g σ) := by
  cases k
  · exfalso; omega
  · exact insertedTrackImplementation_nativePhysicalStrip hL ha hx hy g K A σ hA hK

/-- The number of physical tiles in a word of k gates, before routing back to the main tracks. -/
def endpointWordLength (p d k : ℕ) : ℕ :=
  k + (1 + (Nat.clog p d + (Nat.clog p d + Nat.clog p d)))

/-- Choose the gate-word orientation on an actual native endpoint strip. -/
noncomputable def nativeEndpointWord {p d k : ℕ} [NeZero p]
    (hp : 0 < p) (rev keep : Bool) (g : Fin k → GateTileInstruction d) :
    Fin (endpointWordLength p d k) → PhysicalGateTileInstruction p d :=
  if rev then reversePhysicalGateWord (endpointPhysicalGateWord hp keep g)
  else endpointPhysicalGateWord hp keep g

/-- The designated physical register sites are taken in the digit word's logical order. -/
noncomputable def nativeEndpointDigitCenters {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a+6*endpointWordLength p d k < L) (hy : b+7 ≤ L)
    (hp : 0 < p) (rev keep : Bool) (g : Fin k → GateTileInstruction d) :
    Fin 3 × Fin (Nat.clog p d) ↪
      {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*endpointWordLength p d k) 7} :=
  let centers := physicalGateCenters hL hx hy (nativeEndpointWord hp rev keep g)
  (endpointGateDigitIndex k (Nat.clog p d)).trans (if rev then reverseEndpointCenters centers else centers)

/-- The finite physical map of an endpoint is its digit inclusion applied to the tested unitary. -/
noncomputable def nativeEndpointPhysicalMatrix {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a+6*endpointWordLength p d k < L) (hy : b+7 ≤ L)
    (hp : 2 ≤ p) (rev keep : Bool) (g : Fin k → GateTileInstruction d) :
    Matrix ({v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*endpointWordLength p d k) 7} → Fin p)
      (Fin 3 → Fin d) ℂ :=
  Matrix.basisInclusion (boundaryDigitsSiteEmbedding hp (nativeEndpointDigitCenters hL hx hy (by omega) rev keep g)) *
    gateTileTrackMatrix false (gateTileCoordinateFilter d keep) * gateStripProduct k g

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- In the forward orientation, east label zero leaves the physical endpoint map. -/
theorem nativeEndpoint_forward_effective {p d k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a+6*endpointWordLength p d k < L) (hy : b+7 ≤ L)
    (hp : 2 ≤ p) (keep : Bool) (g : Fin k → GateTileInstruction d)
    (σ : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*endpointWordLength p d k) 7} → Fin p)
    (x : Fin 3 → Fin d) :
    nativePhysicalStripEffective hL hx hy (nativeEndpointWord (by omega) false keep g) σ 0 x =
      nativeEndpointPhysicalMatrix hL hx hy hp false keep g σ x := by
  rw [nativePhysicalStripEffective_eq_physicalWordAtSites]
  exact physicalWordAtSites_endpoint hp keep g _ σ x

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- In the reverse orientation, west label zero leaves the transposed physical endpoint map. -/
theorem nativeEndpoint_reverse_effective {p d k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a+6*endpointWordLength p d k < L) (hy : b+7 ≤ L)
    (hp : 2 ≤ p) (keep : Bool) (g : Fin k → GateTileInstruction d)
    (σ : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6*endpointWordLength p d k) 7} → Fin p)
    (x : Fin 3 → Fin d) :
    nativePhysicalStripEffective hL hx hy (nativeEndpointWord (by omega) true keep g) σ x 0 =
      nativeEndpointPhysicalMatrix hL hx hy hp true keep g σ x := by
  rw [nativePhysicalStripEffective_eq_physicalWordAtSites]
  let c := physicalGateCenters hL hx hy (nativeEndpointWord (by omega) true keep g)
  change physicalWordAtSites (reversePhysicalGateWord (endpointPhysicalGateWord (by omega) keep g)) c σ x 0 = _
  have he := physicalWordAtSites_reverse (endpointPhysicalGateWord (by omega : 0 < p) keep g) c σ
  exact (congrArg (fun M : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ ↦ M x 0) he).trans
    (physicalWordAtSites_endpoint hp keep g (reverseEndpointCenters c) σ x)

end PEPSProofs.GaugeGrouping

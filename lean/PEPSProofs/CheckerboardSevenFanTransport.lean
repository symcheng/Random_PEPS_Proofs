import PEPSProofs.CheckerboardSevenFanCost
import PEPSProofs.CheckerboardSevenFanPending
import PEPSProofs.CheckerboardSevenOpenRelabel

/-! Permuting only unmarked legs leaves both pending and marked directions fixed. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem readBond_rows (M N : Matrix O (Fin D) ℂ) (e : Equiv.Perm O)
    (he : ∀ o d, M o d = N (e o) d) (σ : Bond D) :
    readBond M σ = readBond N σ := by
  rw [readBond_apply, readBond_apply]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, he]
  exact Equiv.sum_comp e (fun o ↦ ∑ i, N o i * ∑ j, σ i j * star (N o j))

omit [Fintype B] in
theorem delivered_relabel {A : X → O → B × Fin D → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) {T : X → X} (hT : MeasurePreserving T μ μ)
    (e : Equiv.Perm O) (b b' : B) (he : ∀ x o d, A (T x) o (b,d) = A x (e o) (b',d))
    (r : ℝ) : delivered μ A r b = delivered μ A r b' := by
  unfold delivered
  have hm := (measurable_delivery hA b r).lintegral_prod_right' (ν := law (Leg D))
  rw [← hT.lintegral_comp hm]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  exact congrArg (readoutInverseEnergy r)
    (readBond_rows (atLabel (A (T x)) b) (atLabel (A x) b') e (he x) (donorDensity y))

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : FrontierFive.Cut G} {K P Q : Type*} [Fintype K] [Fintype P] [Fintype Q]

/-- The new outgoing legs other than the marked one. -/
abbrev Loose (S : Finset c.BoundaryEdge) (D : ℕ) := {e // e ∈ S} → Fin D

local instance looseIndices (S : Finset c.BoundaryEdge) : Fintype {e : c.BoundaryEdge // e ∈ S} :=
  Subtype.fintype _

/-- F contains everything outside S, including the marked coordinate d and
all earlier pending indices p. No factorization is assumed for them. -/
def overlay (S : Finset c.BoundaryEdge) (F : K → Fin D → P → c.BoundaryEdge → Fin D)
    (k : K) (t : (Loose S D × Fin D) × P) (e : c.BoundaryEdge) : Fin D :=
  if he : e ∈ S then t.1.1 ⟨e, he⟩ else F k t.1.2 t.2 e

def exchange (S : Finset c.BoundaryEdge) (b b' : Loose S D) (e : c.BoundaryEdge) :
    Equiv.Perm (Fin D) :=
  if he : e ∈ S then Equiv.swap (b ⟨e, he⟩) (b' ⟨e, he⟩) else Equiv.refl _

omit [Fintype V] [DecidableRel G.Adj] [Fintype K] [Fintype P] in
theorem exchange_overlay (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D)
    (k : K) (b b' : Loose S D) (d : Fin D) (p : P) :
    (fun e ↦ exchange S b b' e (overlay S F k ((b,d),p) e)) = overlay S F k ((b',d),p) := by
  funext e
  by_cases he : e ∈ S <;> simp [exchange, overlay, he]

def frontier (S : Finset c.BoundaryEdge) (F : K → Fin D → P → c.BoundaryEdge → Fin D)
    (φ : Input P Q) (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) :=
  hold φ (kernel c (overlay S F) s w U)

omit [Fintype K] [Fintype Q] in
theorem frontier_measurable (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (o : (K × c.CutRows D 2) × Q)
    (b : Loose S D × Fin D) :
    Measurable (fun z ↦ frontier S F φ s w U z o b) := by
  exact hold_measurable φ (kernel_measurable (overlay S F) s w U) o b

omit [Fintype K] [Fintype Q] in
theorem frontier_relabel (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (b b' : Loose S D) (z : gaussianGraphSamples G D 2)
    (o : (K × c.CutRows D 2) × Q) (d : Fin D) :
    frontier S F φ s w U (relabel (exchange S b b') z) o (b,d) =
      frontier S F φ s w U z ((o.1.1, relabelOutput (exchange S b b') o.1.2),o.2) (b',d) := by
  unfold frontier hold kernel
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [relabel_amplitude, exchange_overlay]

theorem frontier_same (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (b b' : Loose S D) (r : ℝ) :
    delivered (gaussianGraphLaw G D 2) (frontier S F φ s w U) r b =
      delivered (gaussianGraphLaw G D 2) (frontier S F φ s w U) r b' := by
  let e := ((Equiv.refl K).prodCongr (relabelOutput (exchange S b b'))).prodCongr (Equiv.refl Q)
  exact delivered_relabel (frontier_measurable S F φ s w U) (relabel_law (exchange S b b'))
    e b b' (frontier_relabel S F φ s w U b b') r

theorem frontier_split [NeZero D] {R : Type*} [Fintype R] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r) (e : {e : c.BoundaryEdge // e ∈ S})
    (v : Input (Loose S D × Fin D) R) (hv : ‖v‖ = 1) :
    moment (gaussianGraphLaw G D 2) (frontier S F φ s w U) r v ≤
      ∑ i, ENNReal.ofReal (weight (fun t ↦ t.1 e) v i) *
        moment (gaussianGraphLaw G D 2) (frontier S F φ s w U) r (slice (fun t ↦ t.1 e) v i) := by
  refine hold_split hφ e.val (overlay S F) (fun t ↦ t.1 e) ?_ s w U hr v hv
  intro k b p
  simp [overlay, e.property]

end PEPSProofs.ReadoutBorn.SevenBoundary

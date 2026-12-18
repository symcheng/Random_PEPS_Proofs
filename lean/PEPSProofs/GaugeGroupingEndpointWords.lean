import PEPSProofs.GaugeGroupingGateWord
import QICLean.Analysis.UnitaryHaar

/-! Exact finite gate words for the endpoint filters and the three stored output labels. -/

open Matrix ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- The three physical register words, in successive wire order. -/
def endpointDigitInstructions {p d s : ℕ} (hp : 0 < p) (σ : Fin 3 × Fin s → Fin p) :
    Fin (s + (s + s)) → GateTileInstruction d :=
  let wire (i : Fin 3) (j : Fin s) :=
    ((digitGateTileInstruction (d := d) hp i).1, (digitGateTileInstruction (d := d) hp i).2 (σ (i,j)))
  Fin.append (wire 0) (Fin.append (wire 1) (wire 2))

/-- Evaluating the three digit registers at virtual output zero gives exactly the basis inclusion. -/
theorem gateStripProduct_endpointDigitInstructions {p d : ℕ} [NeZero d] (hp : 2 ≤ p)
    (σ : Fin 3 × Fin (Nat.clog p d) → Fin p) (x : Fin 3 → Fin d) :
    gateStripProduct _ (endpointDigitInstructions (by omega : 0 < p) σ) 0 x =
      boundaryDigitsMatrix (Fin 3) hp σ x := by
  unfold endpointDigitInstructions
  rw [gateStripProduct_append, gateStripProduct_append]
  simp_rw [gateStripProduct_digitGateTiles]
  rw [mul_assoc]
  exact (congrArg (fun M : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ ↦ M 0 x)
    (digitGateProducts_place_eq_prodOp (d := d) (by omega : 0 < p) (fun i j ↦ σ (i,j)))).trans
    (digitGateProducts_readout hp σ x)

/-- Gates that emit no physical symbol use only the zero physical row. -/
def fixedPhysicalGate {p d : ℕ} [NeZero p] (g : GateTileInstruction d) :
    PhysicalGateTileInstruction p d :=
  (g.1, fun σ ↦ if σ = 0 then g.2 else 0)

/-- A physical gate word with a unitary, a coordinate filter, and the three digit registers. -/
noncomputable def endpointPhysicalGateWord {p d k s : ℕ} [NeZero p]
    (hp : 0 < p) (keep : Bool) (g : Fin k → GateTileInstruction d) :
    Fin (k + (1 + (s + (s + s)))) → PhysicalGateTileInstruction p d :=
  Fin.append (fixedPhysicalGate ∘ g)
    (Fin.append (fun _ : Fin 1 ↦ fixedPhysicalGate (false, gateTileCoordinateFilter d keep))
      (Fin.append (fun _ : Fin s ↦ digitGateTileInstruction hp 0)
        (Fin.append (fun _ : Fin s ↦ digitGateTileInstruction hp 1)
          (fun _ : Fin s ↦ digitGateTileInstruction hp 2))))

/-- Assign the digits to the matching three register sequences, with fixed gates in row zero. -/
def endpointGateLabels {p k s : ℕ} [NeZero p] (σ : Fin 3 × Fin s → Fin p) :
    Fin (k + (1 + (s + (s + s)))) → Fin p :=
  Fin.append (fun _ : Fin k ↦ 0) (Fin.append (fun _ : Fin 1 ↦ 0)
    (Fin.append (fun j : Fin s ↦ σ (0,j))
      (Fin.append (fun j : Fin s ↦ σ (1,j)) (fun j : Fin s ↦ σ (2,j)))))

/-- Coefficients of a gate word fixed at specified physical outputs. -/
def selectedPhysicalGates {p d n : ℕ} (g : Fin n → PhysicalGateTileInstruction p d) (σ : Fin n → Fin p) :
    Fin n → GateTileInstruction d := fun j ↦ ((g j).1, (g j).2 (σ j))

private theorem selectedPhysicalGates_append {p d n m : ℕ}
    (g : Fin n → PhysicalGateTileInstruction p d) (f : Fin m → PhysicalGateTileInstruction p d)
    (σ : Fin n → Fin p) (τ : Fin m → Fin p) :
    selectedPhysicalGates (Fin.append g f) (Fin.append σ τ) =
      Fin.append (selectedPhysicalGates g σ) (selectedPhysicalGates f τ) := by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [selectedPhysicalGates]

private theorem gateStripProduct_single {d : ℕ} (g : GateTileInstruction d) :
    gateStripProduct 1 (fun _ : Fin 1 ↦ g) = gateTileTrackMatrix g.1 g.2 := by
  simp [gateStripProduct]

/-- The endpoint's selected physical coefficients realize its digit isometry after the filtered gate. -/
theorem gateStripProduct_endpointPhysicalGateWord {p d k : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (keep : Bool) (g : Fin k → GateTileInstruction d)
    (σ : Fin 3 × Fin (Nat.clog p d) → Fin p) (x : Fin 3 → Fin d) :
    gateStripProduct _ (selectedPhysicalGates
      (endpointPhysicalGateWord (by omega : 0 < p) keep g) (endpointGateLabels σ)) 0 x =
    ((boundaryDigitsMatrix (Fin 3) hp * gateTileTrackMatrix false (gateTileCoordinateFilter d keep) *
      gateStripProduct k g) : Matrix (Fin 3 × Fin (Nat.clog p d) → Fin p) (Fin 3 → Fin d) ℂ) σ x := by
  unfold endpointPhysicalGateWord endpointGateLabels
  simp only [selectedPhysicalGates_append]
  have hg : selectedPhysicalGates (fixedPhysicalGate (p := p) ∘ g) (fun _ ↦ 0) = g := by
    funext j
    simp [selectedPhysicalGates, fixedPhysicalGate]
  have hf : selectedPhysicalGates (fun _ : Fin 1 ↦ fixedPhysicalGate
      (p := p) (false, gateTileCoordinateFilter d keep)) (fun _ ↦ 0) =
      fun _ : Fin 1 ↦ (false, gateTileCoordinateFilter d keep) := by
    funext j
    simp [selectedPhysicalGates, fixedPhysicalGate]
  rw [hg, hf]
  change gateStripProduct _ (Fin.append g (Fin.append (fun _ : Fin 1 ↦
    (false, gateTileCoordinateFilter d keep)) (endpointDigitInstructions (by omega : 0 < p) σ))) 0 x = _
  rw [gateStripProduct_append, gateStripProduct_append, gateStripProduct_single]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine congrArg (fun z ↦ z * gateStripProduct k g j x) ?_
  exact Finset.sum_congr rfl fun t _ ↦ by rw [gateStripProduct_endpointDigitInstructions hp]

/-- Opposite-side injection is the reverse physical gate word with every gate transposed. -/
def reversePhysicalGateWord {p d n : ℕ} (g : Fin n → PhysicalGateTileInstruction p d) :
    Fin n → PhysicalGateTileInstruction p d :=
  fun j ↦ ((g j.rev).1, fun σ ↦ ((g j.rev).2 σ)ᵀ)

/-- The same physical labels read in reverse order implement the transpose of the endpoint. -/
theorem gateStripProduct_reversePhysicalGateWord {p d n : ℕ}
    (g : Fin n → PhysicalGateTileInstruction p d) (σ : Fin n → Fin p) :
    gateStripProduct n (selectedPhysicalGates (reversePhysicalGateWord g) (σ ∘ Fin.rev)) =
      (gateStripProduct n (selectedPhysicalGates g σ))ᵀ :=
  gateStripProduct_reverse_transpose (selectedPhysicalGates g σ)

end PEPSProofs.GaugeGrouping

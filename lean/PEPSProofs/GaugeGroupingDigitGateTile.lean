import PEPSProofs.GaugeGroupingPhysicalGateStrip
import PEPSProofs.GaugeGroupingDigitGateProduct
import PEPSProofs.GaugeGroupingBoundaryIsometry

/-! Store any one wire's digit using a physical gate tile and keep the other wires unchanged. -/

open Matrix ManyBody
open scoped BigOperators Matrix Kronecker

namespace PEPSProofs.GaugeGrouping

/-- A clocked tile emits from exactly the selected wire and applies identity to the two others. -/
def digitGateTileInstruction {p d : ℕ} (hp : 0 < p) (i : Fin 3) : PhysicalGateTileInstruction p d :=
  if i = 0 then (false, fun σ ↦ 1 ⊗ₖ digitGateMatrix hp σ)
  else (decide (i = 2), fun σ ↦ digitGateMatrix hp σ ⊗ₖ 1)

/-- The exact native track matrix of a selected digit tile is QICLean's one-site placement. -/
theorem gateTileTrackMatrix_digitGateTile {p d : ℕ} (hp : 0 < p) (i : Fin 3) (σ : Fin p) :
    gateTileTrackMatrix (digitGateTileInstruction (d := d) hp i).1
        ((digitGateTileInstruction (d := d) hp i).2 σ) =
      placeAt (X := Qudits (Fin 3) d) i (digitGateMatrix hp σ) := by
  rw [placeAt_eq_prodOp]
  fin_cases i
  · change gateTileTrackMatrix false (1 ⊗ₖ digitGateMatrix hp σ) = _
    rw [gateTileTrackMatrix_prodOp_lower]
    congr 1
    funext j
    fin_cases j <;> simp
  · change gateTileTrackMatrix false (digitGateMatrix hp σ ⊗ₖ 1) = _
    rw [gateTileTrackMatrix_prodOp_lower]
    congr 1
    funext j
    fin_cases j <;> simp
  · change gateTileTrackMatrix true (digitGateMatrix hp σ ⊗ₖ 1) = _
    rw [gateTileTrackMatrix_prodOp_upper]
    congr 1
    funext j
    fin_cases j <;> simp

/-- A consecutive sequence of digit tiles on one wire is its placed one-wire digit product. -/
theorem gateStripProduct_digitGateTiles {p d n : ℕ} (hp : 0 < p) (i : Fin 3)
    (σ : Fin n → Fin p) :
    gateStripProduct n (fun j ↦
      ((digitGateTileInstruction (d := d) hp i).1, (digitGateTileInstruction (d := d) hp i).2 (σ j))) =
      placeAt (X := Qudits (Fin 3) d) i (digitGateProduct hp n σ) := by
  induction n with
  | zero => rw [gateStripProduct, digitGateProduct, placeAt_one]
  | succ n ih =>
    rw [gateStripProduct, digitGateProduct, placeAt_mul, gateTileTrackMatrix_digitGateTile, ih]

/-- The three groups of digit tiles give the intended product of one-wire transition matrices. -/
theorem digitGateProducts_place_eq_prodOp {p d n : ℕ} (hp : 0 < p) (σ : Fin 3 → Fin n → Fin p) :
    placeAt (X := Qudits (Fin 3) d) 2 (digitGateProduct hp n (σ 2)) *
      (placeAt (X := Qudits (Fin 3) d) 1 (digitGateProduct hp n (σ 1)) *
        placeAt (X := Qudits (Fin 3) d) 0 (digitGateProduct hp n (σ 0))) =
      prodOp (X := Qudits (Fin 3) d) (fun i ↦ digitGateProduct hp n (σ i)) := by
  simp only [placeAt_eq_prodOp, prodOp_mul]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The three fully emitted words constitute the digit isometry on the free endpoint. -/
theorem digitGateProducts_readout {p d : ℕ} [NeZero d] (hp : 2 ≤ p)
    (σ : Fin 3 × Fin (Nat.clog p d) → Fin p) (x : Fin 3 → Fin d) :
    prodOp (X := Qudits (Fin 3) d)
      (fun i ↦ digitGateProduct (by omega : 0 < p) (Nat.clog p d) (fun j ↦ σ (i,j))) 0 x =
      boundaryDigitsMatrix (Fin 3) hp σ x := by
  classical
  rw [prodOp_apply]
  simp_rw [digitGateProduct_complete hp]
  simp only [Pi.zero_apply, true_and, Fintype.prod_boole]
  rw [boundaryDigitsMatrix, Matrix.basisInclusion, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  have h : (∀ i : Fin 3, (fun j ↦ σ (i,j)) = encodedDigits hp (x i)) ↔
      σ = boundaryDigitsEmbedding (Fin 3) hp x := by
    constructor
    · intro he
      funext ⟨i,j⟩
      exact congrFun (he i) j
    · intro he i
      funext j
      exact congrFun he (i,j)
  simp only [h]

end PEPSProofs.GaugeGrouping

import PEPSProofs.GaugeGroupingEndpointWords

/-! Every physical entry of a compiled endpoint is bounded by one. -/

open Matrix
open scoped Matrix Kronecker

namespace PEPSProofs.GaugeGrouping

private def GateWordEntryBound {p d n : ℕ} (g : Fin n → PhysicalGateTileInstruction p d) : Prop :=
  ∀ j σ x y, ‖(g j).2 σ x y‖ ≤ 1

private theorem GateWordEntryBound_append {p d m n : ℕ}
    {g : Fin m → PhysicalGateTileInstruction p d} {h : Fin n → PhysicalGateTileInstruction p d}
    (hg : GateWordEntryBound g) (hh : GateWordEntryBound h) : GateWordEntryBound (Fin.append g h) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i σ x y
    rw [Fin.append_left]
    exact hg i σ x y
  · intro i σ x y
    rw [Fin.append_right]
    exact hh i σ x y

private theorem norm_digitGateTileInstruction_entry {p d : ℕ} (hp : 0 < p) (i : Fin 3)
    (σ : Fin p) (x y : Fin d × Fin d) : ‖(digitGateTileInstruction hp i).2 σ x y‖ ≤ 1 := by
  unfold digitGateTileInstruction
  have hD (a b : Fin d) : ‖digitGateMatrix hp σ a b‖ ≤ 1 := by
    unfold digitGateMatrix
    split <;> simp
  have hI (a b : Fin d) : ‖(1 : Matrix (Fin d) (Fin d) ℂ) a b‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> simp
  split
  · change ‖(1 : Matrix (Fin d) (Fin d) ℂ) x.1 y.1 * digitGateMatrix hp σ x.2 y.2‖ ≤ 1
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hI x.1 y.1) (hD x.2 y.2) (norm_nonneg _) zero_le_one
  · change ‖digitGateMatrix hp σ x.1 y.1 * (1 : Matrix (Fin d) (Fin d) ℂ) x.2 y.2‖ ≤ 1
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hD x.1 y.1) (hI x.2 y.2) (norm_nonneg _) zero_le_one

private theorem norm_fixedPhysicalGate_entry {p d : ℕ} [NeZero p]
    (g : GateTileInstruction d) (hg : ∀ i j, ‖g.2 i j‖ ≤ 1) (σ : Fin p) (x y : Fin d × Fin d) :
    ‖(fixedPhysicalGate g).2 σ x y‖ ≤ 1 := by
  by_cases h : σ = 0
  · exact by simpa [fixedPhysicalGate,h] using hg x y
  · simp [fixedPhysicalGate,h]

/-- The unitary, coordinate-filter, and digit stages all obey the reference entry bound. -/
theorem norm_endpointPhysicalGateWord_entry {p d k s : ℕ} [NeZero p] (hp : 0 < p) (keep : Bool)
    (g : Fin k → GateTileInstruction d) (hg : ∀ j, (g j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (j : Fin (k+(1+(s+(s+s))))) (σ : Fin p) (x y : Fin d × Fin d) :
    ‖(endpointPhysicalGateWord hp keep g j).2 σ x y‖ ≤ 1 := by
  have h : GateWordEntryBound (endpointPhysicalGateWord (s := s) hp keep g) := by
    unfold endpointPhysicalGateWord
    repeat' apply GateWordEntryBound_append
    · exact fun j σ x y ↦ norm_fixedPhysicalGate_entry (g j)
        (Matrix.norm_apply_le_one_of_mem_unitaryGroup (hg j)) σ x y
    · exact fun _ σ x y ↦ norm_fixedPhysicalGate_entry (false,gateTileCoordinateFilter d keep)
        (norm_gateTileCoordinateFilter_entry keep) σ x y
    · exact fun _ σ x y ↦ norm_digitGateTileInstruction_entry hp 0 σ x y
    · exact fun _ σ x y ↦ norm_digitGateTileInstruction_entry hp 1 σ x y
    · exact fun _ σ x y ↦ norm_digitGateTileInstruction_entry hp 2 σ x y
  exact h j σ x y

/-- The opposite spatial orientation preserves every one-entry bound. -/
theorem norm_reversePhysicalGateWord_entry {p d n : ℕ}
    (g : Fin n → PhysicalGateTileInstruction p d) (hg : ∀ j σ i t, ‖(g j).2 σ i t‖ ≤ 1)
    (j : Fin n) (σ : Fin p) (x y : Fin d × Fin d) :
    ‖(reversePhysicalGateWord g j).2 σ x y‖ ≤ 1 :=
  hg j.rev σ y x

end PEPSProofs.GaugeGrouping

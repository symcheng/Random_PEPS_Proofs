import PEPSProofs.GaugeGroupingEndpointWords

/-! The digit gate centers are exactly the independently selectable endpoint registers. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

private def digitBlockPosition {s : ℕ} (i : Fin 3) (j : Fin s) : Fin (s+(s+s)) :=
  ![Fin.castAdd (s+s) j, Fin.natAdd s (Fin.castAdd s j), Fin.natAdd s (Fin.natAdd s j)] i

private theorem digitBlockPosition_val {s : ℕ} (i : Fin 3) (j : Fin s) :
    (digitBlockPosition i j).val = i.val*s + j.val := by
  fin_cases i <;> simp [digitBlockPosition, two_mul, add_assoc]
  omega

/-- The positions in a gate word of the physical digits for all three tracks. -/
def endpointGateDigitIndex (k s : ℕ) : Fin 3 × Fin s ↪ Fin (k+(1+(s+(s+s)))) where
  toFun ij := Fin.natAdd k (Fin.natAdd 1 (digitBlockPosition ij.1 ij.2))
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi := j.isLt
    have hi' := j'.isLt
    have hh := congrArg Fin.val h
    change k+(1+(digitBlockPosition i j).val) = k+(1+(digitBlockPosition i' j').val) at hh
    rw [digitBlockPosition_val, digitBlockPosition_val] at hh
    fin_cases i <;> fin_cases i' <;> simp [two_mul] at hh
    all_goals first | exact Prod.ext rfl (Fin.ext (by omega)) | omega

@[simp] theorem endpointGateLabels_digit {p k s : ℕ} [NeZero p] (σ : Fin 3 × Fin s → Fin p)
    (i : Fin 3) (j : Fin s) :
    endpointGateLabels (k := k) σ (endpointGateDigitIndex k s (i,j)) = σ (i,j) := by
  fin_cases i <;> simp [endpointGateLabels, endpointGateDigitIndex, digitBlockPosition]
  have he : j.addNat s = j.natAdd s := Fin.ext (Nat.add_comm _ _)
  rw [he, Fin.append_right]

/-- The chosen physical labels give zero on every fixed unitary or filter tile. -/
theorem endpointGateLabels_fixed {p k s : ℕ} [NeZero p] (σ : Fin 3 × Fin s → Fin p)
    (j : Fin (k+(1+(s+(s+s))))) (hj : j ∉ Set.range (endpointGateDigitIndex k s)) :
    endpointGateLabels σ j = 0 := by
  revert hj
  refine Fin.addCases ?_ (fun q ↦ ?_) j
  · intro q _
    simp [endpointGateLabels]
  · refine Fin.addCases ?_ (fun t ↦ ?_) q
    · intro t _
      simp [endpointGateLabels]
    · refine Fin.addCases (fun b ↦ ?_) (fun v ↦ ?_) t
      · intro hj
        exact (hj ⟨(0,b),rfl⟩).elim
      · refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) v
        · intro hj
          exact (hj ⟨(1,b),rfl⟩).elim
        · intro hj
          exact (hj ⟨(2,b),rfl⟩).elim

/-- When the fixed gates read zero, the remaining physical selections are exactly
the extracted digit word. -/
theorem endpointGateLabels_eq_of_fixed_zero {p k s : ℕ} [NeZero p]
    (q : Fin (k+(1+(s+(s+s)))) → Fin p)
    (hq : ∀ j, j ∉ Set.range (endpointGateDigitIndex k s) → q j = 0) :
    q = endpointGateLabels (q ∘ endpointGateDigitIndex k s) := by
  funext j
  by_cases hj : j ∈ Set.range (endpointGateDigitIndex k s)
  · obtain ⟨⟨i,t⟩,rfl⟩ := hj
    simp
  · rw [hq j hj, endpointGateLabels_fixed _ _ hj]

private theorem gateTileTrackMatrix_zero {d : ℕ} (a : Bool) :
    gateTileTrackMatrix (d := d) a 0 = 0 := by
  ext y x
  simp [gateTileTrackMatrix]

private theorem gateStripProduct_zero_of_tile {d n : ℕ} (g : Fin n → GateTileInstruction d)
    (j : Fin n) (h : (g j).2 = 0) : gateStripProduct n g = 0 := by
  rw [gateStripProduct_eq_list]
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨g j, List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩), ?_⟩
  rw [h, gateTileTrackMatrix_zero]

/-- A fixed gate selected at a nonzero physical symbol annihilates the whole word. -/
theorem endpointGateWord_zero_of_fixed_nonzero {p d k s : ℕ} [NeZero p]
    (hp : 0 < p) (keep : Bool) (g : Fin k → GateTileInstruction d)
    (q : Fin (k+(1+(s+(s+s)))) → Fin p)
    (j : Fin (k+(1+(s+(s+s))))) (hj : j ∉ Set.range (endpointGateDigitIndex k s))
    (hq : q j ≠ 0) :
    gateStripProduct _ (selectedPhysicalGates (endpointPhysicalGateWord hp keep g) q) = 0 := by
  apply gateStripProduct_zero_of_tile _ j
  change (endpointPhysicalGateWord hp keep g j).2 (q j) = 0
  revert hj hq
  refine Fin.addCases ?_ (fun t ↦ ?_) j
  · intro i _ hq
    simp [endpointPhysicalGateWord, fixedPhysicalGate, hq]
  · refine Fin.addCases ?_ (fun i ↦ ?_) t
    · intro i _ hq
      simp [endpointPhysicalGateWord, fixedPhysicalGate, hq]
    · refine Fin.addCases (fun b ↦ ?_) (fun v ↦ ?_) i
      · intro hi _
        exact (hi ⟨(0,b),rfl⟩).elim
      · refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) v
        · intro hi _
          exact (hi ⟨(1,b),rfl⟩).elim
        · intro hi _
          exact (hi ⟨(2,b),rfl⟩).elim

end PEPSProofs.GaugeGrouping

import PEPSProofs.CheckerboardSevenBondRegroup

/-! Fix both labels of each pair only through its mark before taking norms.
All slots at a bond are summed together inside the same sector. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Classical ENNReal

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "Lab" => Fin 4 → ReplicaLabels Γ (D ^ 2)
local notation "Directions" => Fin 4 → Fin 2
local notation "Field" => TorusVertex L L → WickEightSpin

abbrev Block (K : ℕ) := Fin 4 → Fin K × Fin K
abbrev Pattern := Finset (Fin 4)

def flags {K : ℕ} [NeZero K] (b : Block K) : Pattern :=
  Finset.univ.filter (fun j ↦ b j ≠ (0, 0))

def packed {K : ℕ} (b : Block K) : Fin 8 → Fin K :=
  let p (j : Fin 4) := fun t : Fin 2 ↦ if t = 0 then (b j).1 else (b j).2
  Fin.append (Fin.append (p 0) (p 1)) (Fin.append (p 2) (p 3))

omit [NeZero D] in
theorem packed_eq (l : Lab) (e : Edge Γ) :
    packed (fun t ↦ l t e) = packEight l e := by
  rfl

def accepts (S : Finset TV) (r : TV) (p : Edge Γ → Pattern) : Prop :=
  ∀ t : Fin 4, cluster (checkerboardSevenFaceHalo (L := L))
    (fun x y ↦ ∃ h : (Γ).Adj x y, t ∈ p (Edge.ofAdj h)) r S = S

theorem accepts_flags (S : Finset TV) (r : TV) (l : Lab) :
    accepts S r (fun e ↦ flags (fun t ↦ l t e)) ↔ selected S r l := by
  unfold accepts selected support
  refine forall_congr' fun t ↦ ?_
  have he : (fun x y ↦ ∃ h : (Γ).Adj x y, t ∈ flags (fun j ↦ l j (Edge.ofAdj h))) =
      marked (l t) := by
    funext x y
    simp only [flags, Finset.mem_filter, Finset.mem_univ, true_and, marked]
  rw [he]

def sector (D : ℕ) [NeZero D] (x y : WickEightSpin) (p : Pattern) : ℂ :=
  ∑ b : Block (D ^ 2), if flags b = p then edgeSpin (packed b) x y else 0

def kernel (D : ℕ) [NeZero D] (x y : WickEightSpin) : ℝ :=
  ∑ p : Pattern, ‖sector D x y p‖

theorem kernel_nonneg (x y : WickEightSpin) : 0 ≤ kernel D x y := by
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

def patternOf (l : Lab) : Edge Γ → Pattern := fun e ↦ flags (fun t ↦ l t e)

theorem sector_product (σ : Field) (p : Edge Γ → Pattern) :
    ∏ e : Edge Γ, sector D (σ e.val.1) (σ e.val.2) (p e) =
      ∑ l : Lab, if patternOf l = p then virtualEdges l σ else 0 := by
  unfold sector
  rw [Fintype.prod_sum]
  let E := Equiv.piComm (fun (_ : Fin 4) (_ : Edge Γ) ↦ Fin (D ^ 2) × Fin (D ^ 2))
  symm
  refine Fintype.sum_equiv E _ _ fun l ↦ ?_
  change (if patternOf l = p then virtualEdges l σ else 0) =
    ∏ e : Edge Γ, if patternOf l e = p e then
      edgeSpin (packed (fun t ↦ l t e)) (σ e.val.1) (σ e.val.2) else 0
  by_cases he : patternOf l = p
  · rw [ite_eq_left he]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [ite_eq_left (congrFun he e), packed_eq]
  rw [ite_eq_right he]
  obtain ⟨e, hn⟩ := Function.ne_iff.mp he
  exact (Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)).symm

theorem selectedSum_sectors (S : Finset TV) (r : TV) (σ : Field) :
    selectedSum D S r σ =
      ∑ p ∈ Finset.univ.filter (accepts S r),
        ∏ e : Edge Γ, sector D (σ e.val.1) (σ e.val.2) (p e) := by
  simp_rw [sector_product]
  rw [Finset.sum_comm, selectedSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_ite_eq]
  refine if_congr ?_ rfl rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (accepts_flags S r l).symm

def kernelWeight (D : ℕ) [NeZero D] (σ : Field) :=
  ∏ e : Edge Γ, kernel D (σ e.val.1) (σ e.val.2)

theorem selectedSum_le (S : Finset TV) (r : TV) (σ : Field) :
    ‖selectedSum D S r σ‖ ≤ kernelWeight D σ := by
  rw [selectedSum_sectors]
  refine (norm_sum_le _ _).trans ?_
  unfold kernelWeight kernel
  rw [Fintype.prod_sum]
  simp_rw [norm_prod]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

def fieldBound (D : ℕ) [NeZero D] (h : TV → Option (Fin 2)) (S : Finset TV) (r : TV) : ℝ :=
  16 * ∑ σ ∈ wickEightSupportFields S, price h r σ * kernelWeight D σ

/-- The marked kernel bound uses the sum of the sixteen sector norms on
each edge. The factor 16 in front counts the four independent root signs. -/
theorem fourth_le_kernel (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV)
    (hr : r ∈ S) :
    fourth D h B S r ≤ ENNReal.ofReal (fieldBound D h S r) := by
  refine (fourth_le_fields h B S r hr).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16)
  exact Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (selectedSum_le S r σ) (price_nonneg h r σ)

theorem supportCost_of_kernel (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV)
    (hr : r ∈ S) {A Z K : ℝ≥0∞}
    (ha : ReadoutCutRatioMoment (G := Γ) (D := D) (checkerboardSevenFaceHalo S)
      0 h B (B ∩ exterior S) (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := Γ) (D := D) (checkerboardSevenFaceHalo S)
      0 (fun _ ↦ none) Finset.univ (exterior S) (8 / 3) Z)
    (hk : holderBound (ENNReal.ofReal (fieldBound D h S r)) A Z ≤ K) :
    supportCost D h B S r K := by
  exact ⟨_, A, Z, fourth_le_kernel h B S r hr, ha, hz, hk⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven

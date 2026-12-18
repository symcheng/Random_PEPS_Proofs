import PEPSProofs.CheckerboardSevenBondPairTrace

/-! If either endpoint is outside the ball, the other has one extra closed leg. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}

def ballPairCost (i j : Fin 3) :=
  ENNReal.ofReal (checkerboardSevenInverseEndpoint (SevenDimerCertificate.dimerBlock i j) 0 : ℝ)

theorem ballPairCost_bounds (i j : Fin 3) :
    singleCost true i ≤ ballPairCost i j ∧ singleCost false j ≤ ballPairCost i j := by
  have h : ∀ i j, checkerboardSevenInverseEndpoint (singleBlock true i) 0 ≤
      checkerboardSevenInverseEndpoint (SevenDimerCertificate.dimerBlock i j) 0 ∧
      checkerboardSevenInverseEndpoint (singleBlock false j) 0 ≤
        checkerboardSevenInverseEndpoint (SevenDimerCertificate.dimerBlock i j) 0 := by decide +kernel
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i j).1),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i j).2)⟩

def ballPiece (H : Finset TV) (y : H → Fin 2) (B T U : Finset TV) (A : ℝ≥0∞) : Prop :=
  ReadoutCutRatioMoment (G := Γ) (D := 7) (U \ T) 0 (history H y)
    (B ∩ (Finset.univ \ T)) (B ∩ (Finset.univ \ U)) (8 / 3) A

theorem sharp_enlarge {C R M N : Finset TV} {h : TV → Option (Fin 2)} {A : ℝ≥0∞}
    (hc : C ⊆ R) (hm : ReadoutCutRatioMoment (G := Γ) (D := 7) C 0 h M N (8 / 3) A) :
    ReadoutCutRatioMoment (G := Γ) (D := 7) R 0 h M N (8 / 3) A := by
  refine readoutCut_bound_of_all_exterior_weights R (sharpPower Γ h M N)
    (sharpPower_measurable _ _ _) _ ?_
  intro E hE he
  exact readoutCut_weighted_bound C (sharpPower Γ h M N) E
    (sharpPower_measurable _ _ _) hE (deletionExteriorWeight_mono hc he) A hm

theorem outside_pair {H B : Finset TV} (y : H → Fin 2)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hj : supportDegree Γ T v = j.val + 1) (ho : x ∉ B)
    {dark : Bool} (hc : v ∈ H → dark = true) {A : ℝ≥0∞} (h : singleCost dark j ≤ A) :
    ballPiece H y B T (insert v (insert x T)) A := by
  have hn : v ∉ insert x T := by simp [ha.ne.symm, hv]
  have he : B ∩ (Finset.univ \ T) = B ∩ (Finset.univ \ insert x T) := by
    ext u
    by_cases hu : u = x <;> simp [hu, ho]
  unfold ballPiece
  rw [he]
  exact sharp_enlarge (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _))
    ((single_block H y B (insert x T) hn (second_degree hx ha hj) hc).1.mono_cost h)

theorem ball_pair {H B : Finset TV} (y : H → Fin 2)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (h : x ∈ B → v ∈ B → ballPiece H y B T (insert x (insert v T)) (ballPairCost i j)) :
    ballPiece H y B T (insert x (insert v T)) (ballPairCost i j) := by
  by_cases h₁ : v ∈ B
  · by_cases h₂ : x ∈ B
    · exact h h₂ h₁
    rw [Finset.insert_comm]
    exact outside_pair y hx hv ha hj h₂ (fun h ↦ (hw h).elim) (ballPairCost_bounds i j).2
  exact outside_pair y hv hx ha.symm hi h₁ (fun _ ↦ rfl) (ballPairCost_bounds i j).1

end PEPSProofs.ReadoutBorn.CheckerboardSeven

import PEPSProofs.CheckerboardSevenBondDrift

/-! Reduce the deterministic D=7 shape inequality to local colored windows.
The strip mass bound and the finite table inequality remain independent inputs. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow
local notation "atSite" => readoutEightTorusWindowVertex
local notation "word" => readoutEightTorusWord
local notation "halo" => checkerboardSevenFaceHalo (L := L)
open CheckerboardNine (oriented cornerOffset)

def localScore (P Q : PotentialTable) (f : StripTerms) (c : Bool) (w : W) : ℝ :=
  spinAt c w + coreAt c w - localLaw f c w - (-10960 / 10000000) * occupied w -
    eulerAt w + driftAt P Q c w

/-- The free word contributes exactly zero, so it receives no rounding
allowance. All other valid words must be checked for both center colors. -/
structure WindowChecks (P Q : PotentialTable) (f : StripTerms) : Prop where
  horizontal : ∀ c, P c (fun _ ↦ 2) = 0
  vertical : ∀ c, Q c (fun _ ↦ 2) = 0
  strip : ∀ i c, f i c (fun _ ↦ 2) = 0
  bound : ∀ c w, readoutEightWindowValid w = true → w ≠ (fun _ ↦ 2) →
    localScore P Q f c w ≤ 1 / 1000000

theorem blank_stats :
    occupied (fun _ ↦ 2) = 0 ∧ boundary (fun _ ↦ 2) = 0 ∧
    turnsAt (fun _ ↦ 2) = 0 ∧ eulerAt (fun _ ↦ 2) = 0 := by
  have hn : readoutEightWindowOccupied (fun _ ↦ 2) = 0 := rfl
  have hb : readoutEightWindowBoundary (fun _ ↦ 2) = 0 := by decide
  have hh : readoutEightWindowHoleFour (fun _ ↦ 2) = 0 := by decide
  have ht (i : Fin 8) :
      readoutEightWindowTurn ((fun _ ↦ 2) ∘ readoutEightWindowSymmetry i) = 0 := by
    change readoutEightWindowTurn (fun _ ↦ 2) = 0
    decide
  simp [occupied, boundary, turnsAt, eulerAt, ht, hh, hn, hb]

variable {P Q : PotentialTable} {f : StripTerms}

theorem blank_law (h : WindowChecks P Q f) (c : Bool) :
    localLaw f c (fun _ ↦ 2) = 0 := by
  obtain ⟨hn, hb, ht, _⟩ := blank_stats
  have hu (u : ℝ) : polygonAt u (fun _ ↦ 2) = 0 := by simp [polygonAt, hn, hb, ht]
  have hf (i : Fin 12) : stripAt f i c (fun _ ↦ 2) = 0 := by
    change (f i c (fun _ ↦ 2) + f i c (fun _ ↦ 2)) / 2 = 0
    rw [h.strip, add_zero, zero_div]
  have hz (i : Fin 14) : lawAt f c (fun _ ↦ 2) i = 0 := by
    exact Fin.cases (hu (4 / 5)) (Fin.cases (hu (9 / 10)) hf) i
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hz, zero_mul]

theorem blank_score (h : WindowChecks P Q f) (c : Bool) :
    localScore P Q f c (fun _ ↦ 2) = 0 := by
  obtain ⟨hn, hb, _, he⟩ := blank_stats
  rw [localScore, blank_law h, hn, he, drift_blank P Q h.horizontal h.vertical]
  simp [spinAt, hb, coreAt, blank_tile.1]

omit [Fact (2 < L)] in
theorem active_score (h : WindowChecks P Q f) (he : 2 ∣ L) (phase : ZMod 2)
    (S : Finset TV) (hc : ((Γ).induce (S : Set TV)).Connected) (hn : 2 ≤ S.card) :
    (∑ x, localScore P Q f (whiteSite he phase x) (word S x)) ≤
      25 / 1000000 * S.card := by
  let g (x : TV) := localScore P Q f (whiteSite he phase x) (word S x)
  have eq : (∑ x ∈ readoutEightActiveWindows S, g x) = ∑ x, g x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    unfold g
    rw [readoutEight_torusWord_eq_free_of_not_active S x hx, blank_score h]
  have hg (x : TV) : g x ≤ 1 / 1000000 := by
    by_cases hx : word S x = (fun _ ↦ 2)
    · unfold g
      rw [hx, blank_score h]
      norm_num
    exact h.bound _ _ (readoutEight_torusWord_valid S hc hn x) hx
  change (∑ x, g x) ≤ _
  rw [← eq]
  refine (Finset.sum_le_sum fun x _ ↦ hg x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have ha : ((readoutEightActiveWindows S).card : ℝ) ≤ 25 * S.card := by
    exact_mod_cast card_readoutEightActiveWindows_le S
  linarith only [ha]

theorem window_budget (h : WindowChecks P Q f) (he : 2 ∣ L) (phase : ZMod 2) :
    WindowBudget he phase (stripScores f he phase) := by
  intro S hc hn
  have hw := active_score h he phase S hc hn
  simp only [localScore, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hw
  rw [sum_spinAt, sum_localLaw, sum_occupied, sum_eulerAt, drift_cancels] at hw
  unfold shapeLog
  linarith only [hw, core_sum he phase S]

def StripChecks (f : StripTerms) (H : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] [Fact (1 < l)] [Fact (2 < l)], 100 ≤ l →
    ∀ (he : 2 ∣ l) (phase : ZMod 2), StripCount (stripScores f he phase) H

theorem shape_checks {H : ℝ} (h : WindowChecks P Q f) (hf : StripChecks f H) :
    ShapeChecks H := by
  intro l _ _ _ hl he phase
  exact ⟨_, hf l hl he phase, window_budget h he phase⟩

/-- Test codes before quotienting by the anti-diagonal reflection. -/
def CodeChecks (P Q : PotentialTable) (f : StripTerms) : Prop :=
  ∀ (c : Bool) (n : Fin (3 ^ 9)),
    let w : W := readoutEightWordDecode n.val
    readoutEightWindowValid w = true → readoutEightWindowFree w = false →
      localScore P Q f c w ≤ 1 / 1000000

theorem windows_of_codes (hp : ∀ c, P c (fun _ ↦ 2) = 0)
    (hq : ∀ c, Q c (fun _ ↦ 2) = 0) (hf : ∀ i c, f i c (fun _ ↦ 2) = 0)
    (h : CodeChecks P Q f) : WindowChecks P Q f := by
  refine ⟨hp, hq, hf, ?_⟩
  intro c w hw hn
  have hc := h c (readoutEightWordCode w)
  have he : (readoutEightWordDecode (readoutEightWordCode w).val : W) = w :=
    funext (readoutEight_wordDecode_code w)
  rw [he] at hc
  apply hc hw
  by_contra! ht
  have hfree : readoutEightWindowFree w = true := by simpa using ht
  unfold readoutEightWindowFree at hfree
  apply hn
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp hfree i (List.mem_finRange i))

theorem joint_of_windows (hs : SpinChecks) (hp : PolygonSeriesBound) {H K : ℝ}
    (hH : 1 ≤ H) (h : WindowChecks P Q f) (hf : StripChecks f H) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  exact joint_of_checks hs hp hH (shape_checks h hf) hc

end PEPSProofs.ReadoutBorn.CheckerboardSeven

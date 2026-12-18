import PEPSProofs.CheckerboardSevenBondAverage

/-! The twelve exact log scores obey the uniform torus strip bound, simultaneously in both colors. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow

structure StripLaw where
  height : ℕ
  kernel : StripKernel height

abbrev StripFamily := Fin 12 → StripLaw

def exactScores (q : StripFamily) : StripTerms := fun i ↦ stripLog (q i).kernel

variable (q : StripFamily)

theorem family_budget : ∃ K, 0 ≤ K ∧ ∀ i, KernelBudget (q i).kernel K := by
  choose b hb using fun i ↦ exists_budget (q i).kernel
  obtain ⟨K, hk⟩ := (Set.finite_range b).bddAbove
  exact ⟨max 0 K, le_max_left _ _, fun i ↦ (hb i).mono
    ((hk (Set.mem_range_self i)).trans (le_max_right _ _))⟩

omit [Fact (2 < L)] in
theorem orientation_pair (i : Fin 12) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    (Fintype.card Bool : ℝ) * stripScores (exactScores q) he phase i S =
      ∑ d : Bool, directionLog (q i).kernel he phase d S := by
  rw [Fintype.card_bool, Fintype.sum_bool]
  simp only [stripScores, stripAt, exactScores, directionLog, siteLog, CheckerboardNine.oriented,
    facing, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_div, Finset.sum_add_distrib]
  push_cast
  ring

theorem strip_checks : ∃ H, 1 ≤ H ∧ StripChecks (exactScores q) H := by
  obtain ⟨K, hk, hb⟩ := family_budget q
  refine ⟨Real.exp (125 * K), Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro l _ _ _ _ he phase i v n _
  exact average_mass
    (fun d (S : RootedTorusSupport v n) ↦ directionLog (q i).kernel he phase d S.val)
    _ _ (fun d ↦ direction_mass (q i).kernel he phase d (hb i) v n)
    (fun S ↦ (orientation_pair q i he phase S.val).le)

theorem joint_of_codes {P Q : PotentialTable} {K : ℝ}
    (hs : SpinChecks) (hp : PolygonSeriesBound)
    (hP : ∀ c, P c (fun _ ↦ 2) = 0) (hQ : ∀ c, Q c (fun _ ↦ 2) = 0)
    (hw : CodeChecks P Q (exactScores q)) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  obtain ⟨H,hH,hf⟩ := strip_checks q
  exact joint_of_windows hs hp hH
    (windows_of_codes hP hQ (fun i ↦ stripLog_free (q i).kernel) hw) hf hc

end PEPSProofs.ReadoutBorn.CheckerboardSeven

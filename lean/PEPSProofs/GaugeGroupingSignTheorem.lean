import PEPSProofs.GaugeGroupingPackedReference

/-! The fixed- and growing-budget assertions of the arbitrary-gauge theorem. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

namespace PEPSProofs.GaugeGrouping

private theorem referenceWidth_eq_add {p D : ℕ} [NeZero D] (g : GaugeReferenceCircuit p D) (B : ℕ) :
    g.width B = B + g.width 0 := by
  unfold GaugeReferenceCircuit.width nativeGaugeReferenceWidth
  omega

private theorem referenceHeight_pos {p D : ℕ} [NeZero D] (g : GaugeReferenceCircuit p D) : 0 < g.height := by
  unfold GaugeReferenceCircuit.height
  omega

private theorem referenceWidth_pos {p D : ℕ} [NeZero D] (g : GaugeReferenceCircuit p D) (B : ℕ) :
    0 < g.width B := by
  unfold GaugeReferenceCircuit.width nativeGaugeReferenceWidth
  omega

/-- The same positive constants control every admissible partition and gauge. -/
theorem torusGaugeGrouping_fixed (p D B : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (_hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L →
      ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
        (law (TorusVertex L L × TorusEntry p D)).real
          (torusLargeSignEvent Labels B (Real.exp (-c * (L : ℝ) ^ 2))) ≤
            Real.exp (-c' * (L : ℝ) ^ 2) := by
  let _ : NeZero p := ⟨by omega⟩
  let _ : NeZero D := ⟨by omega⟩
  obtain ⟨g⟩ := exists_gaugeReferenceCircuit p D hD
  obtain ⟨ρ, hρ, hRadius⟩ := g.exists_radius
  have hh := referenceHeight_pos g
  have hw := referenceWidth_pos g B
  let u := ρ / (g.width B : ℝ)
  have hu : 0 < u := div_pos hρ (by exact_mod_cast hw)
  obtain ⟨hu₁, hsmall⟩ := hRadius (g.width B) hw
  let a := rectangleGoodMassLower p D g.height (g.width B) u / (8 * (g.height : ℝ) * g.width B)
  have ha : 0 < a := by unfold a rectangleGoodMassLower; positivity
  let L₀ := max 8 (max (g.height + 1) (g.width B + 1))
  refine ⟨a * Real.log 2, mul_pos ha (Real.log_pos (by norm_num)), a / 4, by positivity, L₀, ?_⟩
  intro L hL _ _ _ Labels
  have h8 : 8 ≤ L := (le_max_left _ _).trans hL
  have hfit : g.height < L := by
    have h : g.height + 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    omega
  have wfit : g.width B < L := by
    have h : g.width B + 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    omega
  have hLocal := g.torusGaugeRectanglesValid Labels hp hD h8 B hfit wfit u hu.le hu₁ hsmall
  exact (torusLargeSignEvent_measure_le_fixedWidth_of_local Labels (g.packedReference hp h8 B) u
    (g.norm_packedReference_le_one hp h8 B) hu hu₁ hh hw hfit.le wfit.le hLocal).2.2

/-- The growing-budget assertion, with a deterministic count whose logarithm
is asymptotic to the logarithm of the volume, with an eventually positive exponent. -/
theorem torusGaugeGrouping_growing (p D : ℕ) (hp : 2 ≤ p) (hD : 2 ≤ D) (budget : ℕ → ℕ)
    (_hbudget : ∀ n, 1 ≤ budget n)
    (hsmall : Tendsto (fun n : ℕ ↦ (budget n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ᶠ n in atTop, 0 < g n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → ∀ [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (Labels : Type*),
        1 - Real.exp (-(g (L ^ 2)) / 4) ≤ (law (TorusVertex L L × TorusEntry p D)).real
          (torusLargeSignEvent Labels (budget (L ^ 2)) ((2 : ℝ) ^ (-(g (L ^ 2)))))ᶜ := by
  let _ : NeZero p := ⟨by omega⟩
  let _ : NeZero D := ⟨by omega⟩
  obtain ⟨ref⟩ := exists_gaugeReferenceCircuit p D hD
  obtain ⟨ρ, hρ, hRadius⟩ := ref.exists_radius
  have hh := referenceHeight_pos ref
  let w := fun n ↦ ref.width (budget n)
  let g := fun n ↦ torusGaugeCountCutoff (Nat.sqrt n) ref.height (w n) p D (ρ / w n)
  have hw (n : ℕ) : 0 < w n := referenceWidth_pos ref (budget n)
  have hs : Tendsto (fun n : ℕ ↦ (w n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have hWidth : w = fun n ↦ budget n + ref.width 0 := funext fun n ↦ referenceWidth_eq_add ref (budget n)
    rw [hWidth]
    exact width_add_const_small budget (ref.width 0) hsmall
  have hlim := torusGaugeCountCutoff_log_growth p D ref.height hh w
    (Eventually.of_forall fun n ↦ Nat.succ_le_of_lt (hw n)) hρ hs
  have hs' := width_add_const_small budget (ref.width 0 + 1) hsmall
  have hfits := width_fits_sqrt (fun n ↦ budget n + (ref.width 0 + 1))
    (Eventually.of_forall fun _ ↦ by omega) hs'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfits
  let L₀ := max 8 (max (ref.height + 1) N₀)
  have hpos : ∀ᶠ n in atTop, 0 < g n := by
    have fits := width_fits_sqrt w (Eventually.of_forall fun n ↦ hw n) hs
    filter_upwards [eventually_ge_atTop (ref.height ^ 2), fits] with n hn hfit
    have hw' := hw n
    have hcount : 0 < packedRectangleCount (Nat.sqrt n) ref.height (w n) :=
      Nat.mul_pos (Nat.div_pos (Nat.le_sqrt'.mpr hn) hh) (Nat.div_pos hfit hw')
    unfold g torusGaugeCountCutoff rectangleGoodMassLower
    positivity
  refine ⟨g, hpos, hlim, L₀, ?_⟩
  intro L hL _ _ _ Labels
  let B := budget (L ^ 2)
  have h8 : 8 ≤ L := (le_max_left _ _).trans hL
  have hfit : ref.height < L := by
    have h : ref.height + 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    omega
  have hN : N₀ ≤ L ^ 2 := ((le_max_right _ _).trans ((le_max_right _ _).trans hL)).trans (by
    have hLpos : 1 ≤ L := by omega
    simpa [pow_two] using Nat.mul_le_mul_left L hLpos)
  have wfit : ref.width B < L := by
    have h := hN₀ (L ^ 2) hN
    rw [Nat.sqrt_eq'] at h
    change B + (ref.width 0 + 1) ≤ L at h
    rw [referenceWidth_eq_add]
    omega
  let u := ρ / (ref.width B : ℝ)
  have hu : 0 < u := div_pos hρ (by exact_mod_cast referenceWidth_pos ref B)
  obtain ⟨hu₁, hsmall'⟩ := hRadius (ref.width B) (referenceWidth_pos ref B)
  have hLocal := ref.torusGaugeRectanglesValid Labels hp hD h8 B hfit wfit u hu.le hu₁ hsmall'
  have hprob := torusLargeSignEvent_measure_le_of_local Labels (ref.packedReference hp h8 B) u
    (ref.norm_packedReference_le_one hp h8 B) hu.le hu₁ hLocal
  have hg : g (L ^ 2) = torusGaugeCountCutoff L ref.height (ref.width B) p D u := by
    simp only [g, w, B, u, Nat.sqrt_eq']
  rw [measureReal_compl (isOpen_torusLargeSignEvent Labels _ (by positivity)).measurableSet, probReal_univ]
  apply sub_le_sub_left
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), mul_comm, hg]
  exact hprob

end PEPSProofs.GaugeGrouping

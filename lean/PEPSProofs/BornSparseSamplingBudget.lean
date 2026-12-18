import PEPSProofs.AdaptiveSequentialSampling
import PEPSProofs.CircuitSparse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! Execute the sparse sharp-history sampler using one uniform input per
draw, with an arithmetic count for the entire adaptive execution. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (normalizedMass transcript)

section Categorical

/-- Scan a categorical probability vector. Every step performs a comparison,
and each skipped entry performs one subtraction before moving to the tail. -/
def countedCategoricalSearch : (p : ℕ) → (Fin p → ℝ) → ℝ → Arithmetic (Option (Fin p))
  | 0, _, _ => pure none
  | p + 1, w, u =>
    if u < w 0 then WriterT.mk (some 0, Multiplicative.ofAdd 1)
    else do
      let v ← WriterT.mk (u - w 0, Multiplicative.ofAdd 2)
      let a ← countedCategoricalSearch p (w ∘ Fin.succ) v
      pure (a.map Fin.succ)

/-- Supply a default on the endpoint where the uniform draw equals the
total mass of the vector. -/
def countedCategorical {p : ℕ} [NeZero p] (w : Fin p → ℝ)
    (u : unitInterval) : Arithmetic (Fin p) := do
  let a ← countedCategoricalSearch p w u
  pure (a.getD 0)

private theorem countedCategoricalSearch_cost (p : ℕ) (w : Fin p → ℝ) (u : ℝ) :
    Multiplicative.toAdd (countedCategoricalSearch p w u).run.2 ≤ 2 * p := by
  induction p generalizing u with
  | zero =>
    rw [countedCategoricalSearch, run_pure]
    exact Nat.zero_le _
  | succ n ih =>
    by_cases hu : u < w 0
    · rw [countedCategoricalSearch, ite_eq_left hu, WriterT.run_mk]
      change 1 ≤ 2 * (n + 1)
      omega
    · simp only [countedCategoricalSearch, ite_eq_right hu, run_bind, run_pure, WriterT.run_mk]
      change 2 + (Multiplicative.toAdd (countedCategoricalSearch n (w ∘ Fin.succ) (u - w 0)).run.2 + 0) ≤
        2 * (n + 1)
      have ht := ih (w ∘ Fin.succ) (u - w 0)
      omega

/-- The categorical scan uses at most two scalar operations per possible
outcome, including comparisons. -/
theorem countedCategorical_cost {p : ℕ} [NeZero p] (w : Fin p → ℝ) (u : unitInterval) :
    Multiplicative.toAdd (countedCategorical w u).run.2 ≤ 2 * p := by
  simp only [countedCategorical, run_bind, run_pure]
  change Multiplicative.toAdd (countedCategoricalSearch p w u).run.2 + 0 ≤ 2 * p
  simpa only [Nat.add_zero] using countedCategoricalSearch_cost p w (u : ℝ)

/-- Lower endpoint of the uniform acceptance interval for one entry. -/
private def categoricalLower : (p : ℕ) → (Fin p → ℝ) → Fin p → ℝ
  | 0, _ => Fin.elim0
  | p + 1, w => Fin.cases 0 (fun a ↦ w 0 + categoricalLower p (w ∘ Fin.succ) a)

private theorem categoricalLower_bounds {p : ℕ} (w : Fin p → ℝ) (hw : ∀ a, 0 ≤ w a)
    (a : Fin p) : 0 ≤ categoricalLower p w a ∧ categoricalLower p w a + w a ≤ ∑ b, w b := by
  induction p with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp only [categoricalLower, Fin.cases_zero, zero_add, Fin.sum_univ_succ]
      exact ⟨le_rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ hw b.succ)⟩
    · obtain ⟨hl, hu⟩ := ih (w ∘ Fin.succ) (fun b ↦ hw b.succ) j
      simp only [categoricalLower, Fin.cases_succ, Fin.sum_univ_succ, Function.comp_apply] at *
      exact ⟨add_nonneg (hw 0) hl, by linarith only [hu]⟩

private theorem countedCategoricalSearch_some_iff {p : ℕ} (w : Fin p → ℝ) (hw : ∀ a, 0 ≤ w a)
    (u : ℝ) (hu : 0 ≤ u) (a : Fin p) :
    (countedCategoricalSearch p w u).run.1 = some a ↔
      categoricalLower p w a ≤ u ∧ u < categoricalLower p w a + w a := by
  induction p generalizing u with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · by_cases h : u < w 0
      · simp [countedCategoricalSearch, h, categoricalLower, hu, WriterT.run_mk]
      · simp only [countedCategoricalSearch, h, ite_false, run_bind, run_pure, WriterT.run_mk,
          categoricalLower, Fin.cases_zero, zero_add, and_false, iff_false]
        cases (countedCategoricalSearch n (w ∘ Fin.succ) (u - w 0)).run.1 <;>
          simp [Fin.succ_ne_zero]
    · by_cases h : u < w 0
      · have hL := (categoricalLower_bounds (w ∘ Fin.succ) (fun b ↦ hw b.succ) j).1
        have hLower : ¬ w 0 + categoricalLower n (w ∘ Fin.succ) j ≤ u := by
          linarith only [h, hL]
        simp [countedCategoricalSearch, h, categoricalLower, WriterT.run_mk, hLower, Ne.symm (Fin.succ_ne_zero j)]
      · have hRec := ih (w ∘ Fin.succ) (fun b ↦ hw b.succ) (u - w 0)
          (sub_nonneg.mpr (le_of_not_gt h)) j
        have heq : ((countedCategoricalSearch n (w ∘ Fin.succ) (u - w 0)).run.1.map Fin.succ = some j.succ) ↔
            (countedCategoricalSearch n (w ∘ Fin.succ) (u - w 0)).run.1 = some j := by
          cases (countedCategoricalSearch n (w ∘ Fin.succ) (u - w 0)).run.1 <;> simp
        simp only [countedCategoricalSearch, h, ite_false, run_bind, run_pure, WriterT.run_mk,
          categoricalLower, Fin.cases_succ, heq] at *
        rw [hRec]
        simp only [Function.comp_apply]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

private theorem countedCategoricalSearch_exists {p : ℕ} (w : Fin p → ℝ)
    (u : ℝ) (hu₀ : 0 ≤ u) (hu : u < ∑ a, w a) :
    ∃ a, (countedCategoricalSearch p w u).run.1 = some a := by
  induction p generalizing u with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hu
    exact False.elim ((not_lt_of_ge hu₀) hu)
  | succ n ih =>
    by_cases h : u < w 0
    · exact ⟨0, by simp [countedCategoricalSearch, h, WriterT.run_mk]⟩
    · have ht : u - w 0 < ∑ a, (w ∘ Fin.succ) a := by
        rw [Fin.sum_univ_succ] at hu
        exact sub_lt_iff_lt_add'.mpr hu
      obtain ⟨a, ha⟩ := ih (w ∘ Fin.succ) (u - w 0) (sub_nonneg.mpr (le_of_not_gt h)) ht
      exact ⟨a.succ, by
        simp only [countedCategoricalSearch, ite_eq_right h, run_bind, run_pure, WriterT.run_mk, ha,
          Option.map_some]⟩

private theorem countedCategorical_eq_iff_of_lt_one {p : ℕ} [NeZero p] (w : Fin p → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (a : Fin p)
    (u : unitInterval) (hu : (u : ℝ) < 1) :
    (countedCategorical w u).run.1 = a ↔
      categoricalLower p w a ≤ (u : ℝ) ∧ (u : ℝ) < categoricalLower p w a + w a := by
  obtain ⟨b, hb⟩ := countedCategoricalSearch_exists w u (unitInterval.nonneg u) (by rwa [hs])
  have hiff := countedCategoricalSearch_some_iff w hw u (unitInterval.nonneg u) a
  have hOut : (countedCategorical w u).run.1 = b := by
    simp only [countedCategorical, run_bind, run_pure, hb, Option.getD_some]
  rwa [hb, Option.some.injEq, ← hOut] at hiff

private theorem measurableSet_countedCategorical_fiber {p : ℕ} [NeZero p] (w : Fin p → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (a : Fin p) :
    MeasurableSet {u : unitInterval | (countedCategorical w u).run.1 = a} := by
  let band : Set unitInterval :=
    Subtype.val ⁻¹' Set.Ico (categoricalLower p w a) (categoricalLower p w a + w a)
  let endpoint : Set unitInterval :=
    if (countedCategorical w 1).run.1 = a then {1} else ∅
  have hBand : MeasurableSet band := measurable_subtype_coe measurableSet_Ico
  have hEndpoint : MeasurableSet endpoint := by
    by_cases h : (countedCategorical w 1).run.1 = a <;> simp [endpoint, h]
  suffices h : {u : unitInterval | (countedCategorical w u).run.1 = a} = band ∪ endpoint by
    rw [h]
    exact hBand.union hEndpoint
  ext u
  rcases lt_or_eq_of_le u.property.2 with hu | hu
  · have hne : u ≠ 1 := fun h ↦ hu.ne (congrArg Subtype.val h)
    have hNot : u ∉ endpoint := by
      by_cases h : (countedCategorical w 1).run.1 = a <;> simp [endpoint, h, hne]
    simpa only [Set.mem_ofPred_eq, Set.mem_union, hNot, or_false, band, Set.mem_preimage, Set.mem_Ico]
      using countedCategorical_eq_iff_of_lt_one w hw hs a u hu
  · have he : u = 1 := Subtype.ext hu
    subst u
    have hLimit := (categoricalLower_bounds w hw a).2.trans_eq hs
    have hNot : (1 : unitInterval) ∉ band := fun h ↦ (not_lt_of_ge hLimit) h.2
    by_cases h : (countedCategorical w 1).run.1 = a <;> simp [endpoint, h, hNot]

/-- The intervals of the counted categorical scan have exactly the
prescribed probabilities under the uniform law. -/
theorem volume_countedCategorical {p : ℕ} [NeZero p] (w : Fin p → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (a : Fin p) :
    volume {u : unitInterval | (countedCategorical w u).run.1 = a} = ENNReal.ofReal (w a) := by
  obtain ⟨hl, hh⟩ := categoricalLower_bounds w hw a
  rw [hs] at hh
  let l : unitInterval := ⟨categoricalLower p w a, hl, by linarith only [hh, hw a]⟩
  let t : unitInterval := ⟨categoricalLower p w a + w a, add_nonneg hl (hw a), hh⟩
  have hgood : ∀ᵐ u : unitInterval ∂volume, (u : ℝ) < 1 := by
    rw [ae_iff]
    have he : {u : unitInterval | ¬ (u : ℝ) < 1} = Set.Ici (1 : unitInterval) := by
      ext u
      exact not_lt
    rw [he, unitInterval.volume_Ici]
    change ENNReal.ofReal (1 - 1) = 0
    simp
  have hSets : {u : unitInterval | (countedCategorical w u).run.1 = a} =ᵐ[volume] Set.Ico l t := by
    filter_upwards [hgood] with u hu
    exact propext (countedCategorical_eq_iff_of_lt_one w hw hs a u hu)
  rw [measure_congr hSets, unitInterval.volume_Ico]
  change ENNReal.ofReal (categoricalLower p w a + w a - categoricalLower p w a) = _
  congr 1
  ring

end Categorical

section Execution

variable {p : ℕ} [NeZero p]

/-- Run the conditional categorical laws using one uniform coordinate
for each appended outcome. -/
def categoricalTranscript (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ) :
    (n : ℕ) → (Fin n → unitInterval) → (Fin n → Fin p)
  | 0, _ => Fin.elim0
  | n + 1, u =>
    let h := categoricalTranscript P n (Fin.init u)
    Fin.snoc h (countedCategorical (P n h) (u (Fin.last n))).run.1

private def categoricalTranscriptBox (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ) :
    (n : ℕ) → (Fin n → Fin p) → (Fin n → Set unitInterval)
  | 0, _ => Fin.elim0
  | n + 1, h => Fin.snoc (categoricalTranscriptBox P n (Fin.init h))
      {u | (countedCategorical (P n (Fin.init h)) u).run.1 = h (Fin.last n)}

private theorem categoricalTranscript_preimage (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ)
    (n : ℕ) (h : Fin n → Fin p) :
    {u | categoricalTranscript P n u = h} = Set.pi Set.univ (categoricalTranscriptBox P n h) := by
  induction n with
  | zero => ext u; simp [categoricalTranscript, Subsingleton.elim (Fin.elim0 : Fin 0 → Fin p) h]
  | succ n ih =>
    ext u
    change Fin.snoc _ _ = h ↔ _
    nth_rewrite 1 [← Fin.snoc_init_self h]
    rw [Fin.snoc_inj]
    have hr : categoricalTranscript P n (Fin.init u) = Fin.init h ↔
        ∀ i, (Fin.init u) i ∈ categoricalTranscriptBox P n (Fin.init h) i := by
      simpa only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        using Set.ext_iff.mp (ih (Fin.init h)) (Fin.init u)
    simp only [categoricalTranscriptBox, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_iff_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hb⟩
      exact ⟨hp ▸ hb, hr.mp hp⟩
    · rintro ⟨hb, hp⟩
      exact ⟨hr.mpr hp, (hr.mpr hp).symm ▸ hb⟩

private theorem categoricalTranscriptBox_mass (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ)
    (hp : ∀ n h a, 0 ≤ P n h a) (hs : ∀ n h, ∑ a, P n h a = 1)
    (n : ℕ) (h : Fin n → Fin p) :
    (∏ i, volume (categoricalTranscriptBox P n h i)) = ENNReal.ofReal (transcript P n h) := by
  induction n with
  | zero => simp [transcript]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [categoricalTranscriptBox, Fin.snoc_castSucc, Fin.snoc_last, ih,
      volume_countedCategorical _ (hp _ _) (hs _ _), transcript,
      ENNReal.ofReal_mul (SequentialSampling.transcript_nonneg P hp n (Fin.init h))]

/-- The sampler driven by independent uniform draws has the transcript law
given by the successive categorical kernels. -/
theorem categoricalTranscript_law (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ)
    (hp : ∀ n h a, 0 ≤ P n h a) (hs : ∀ n h, ∑ a, P n h a = 1) (n : ℕ) (h : Fin n → Fin p) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))
      {u | categoricalTranscript P n u = h} = ENNReal.ofReal (transcript P n h) := by
  rw [categoricalTranscript_preimage, Measure.pi_pi, categoricalTranscriptBox_mass _ hp hs]

private theorem measurableSet_categoricalTranscript_fiber
    (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ)
    (hp : ∀ n h a, 0 ≤ P n h a) (hs : ∀ n h, ∑ a, P n h a = 1) (n : ℕ) (h : Fin n → Fin p) :
    MeasurableSet {u | categoricalTranscript P n u = h} := by
  rw [categoricalTranscript_preimage]
  apply MeasurableSet.univ_pi
  intro i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [categoricalTranscriptBox, Fin.snoc_last] using
        measurableSet_countedCategorical_fiber (P n (Fin.init h)) (hp n _) (hs n _) (h (Fin.last n))
    · simpa only [categoricalTranscriptBox, Fin.snoc_castSucc] using ih (Fin.init h) j

/-- A deterministic observable of the categorical run has the
corresponding sum of transcript masses on its fiber. -/
theorem categoricalTranscript_record_law {n : ℕ} {Record : Type*} [DecidableEq Record]
    (P : ∀ t : ℕ, (Fin t → Fin p) → Fin p → ℝ)
    (hp : ∀ t h a, 0 ≤ P t h a) (hs : ∀ t h, ∑ a, P t h a = 1)
    (f : (Fin n → Fin p) → Record) (a : Record) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)).real
        {u | f (categoricalTranscript P n u) = a} =
      SequentialSampling.recordMass f (transcript P n) a := by
  classical
  let T := Finset.univ.filter fun h ↦ f h = a
  let S (h : Fin n → Fin p) := {u | categoricalTranscript P n u = h}
  have hSet : {u | f (categoricalTranscript P n u) = a} = ⋃ h ∈ T, S h := by
    ext u
    simp only [T, S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      exact ⟨_, ha, rfl⟩
    · rintro ⟨h, ha, he⟩
      exact (congrArg f he).trans ha
  have hd : Set.PairwiseDisjoint (↑T : Set (Fin n → Fin p)) S := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun u hi hj ↦ hij (hi.symm.trans hj)
  rw [hSet, measureReal_biUnion_finset hd (fun h _ ↦ measurableSet_categoricalTranscript_fiber P hp hs n h)]
  unfold SequentialSampling.recordMass
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [measureReal_def, show S h = {u | categoricalTranscript P n u = h} from rfl,
    categoricalTranscript_law P hp hs, ENNReal.toReal_ofReal (SequentialSampling.transcript_nonneg P hp n h)]

/-- Read an independent uniform input at each call and append the
categorical choice made from the conditional vector already computed. -/
def countedCategoricalTranscript
    (K : ∀ n : ℕ, (Fin n → Fin p) → Arithmetic (Vector ℝ p)) :
    (n : ℕ) → (Fin n → unitInterval) → Arithmetic (Fin n → Fin p)
  | 0, _ => pure Fin.elim0
  | n + 1, u => do
    let h ← countedCategoricalTranscript K n (Fin.init u)
    let weights ← K n h
    let a ← countedCategorical (fun j : Fin p ↦ weights[j.val]) (u (Fin.last n))
    pure (Fin.snoc h a)

theorem countedCategoricalTranscript_value
    (K : ∀ n : ℕ, (Fin n → Fin p) → Arithmetic (Vector ℝ p))
    (P : ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ) (k : ℕ)
    (hK : ∀ n < k, ∀ h, (K n h).run.1 = Vector.ofFn (P n h))
    (n : ℕ) (hn : n ≤ k) (u : Fin n → unitInterval) :
    (countedCategoricalTranscript K n u).run.1 = categoricalTranscript P n u := by
  induction n with
  | zero => rw [countedCategoricalTranscript, categoricalTranscript, run_pure]
  | succ n ih =>
    simp only [countedCategoricalTranscript, categoricalTranscript, run_bind, run_pure,
      ih (by omega : n ≤ k), hK n (by omega : n < k), Vector.getElem_ofFn]

/-- Each actual execution spends at most the sum of the uniform conditional
budget and the linear categorical scan budget at every past draw. -/
theorem countedCategoricalTranscript_cost
    (K : ∀ n : ℕ, (Fin n → Fin p) → Arithmetic (Vector ℝ p)) (k c : ℕ)
    (hK : ∀ n < k, ∀ h, Multiplicative.toAdd (K n h).run.2 ≤ c)
    (n : ℕ) (hn : n ≤ k) (u : Fin n → unitInterval) :
    Multiplicative.toAdd (countedCategoricalTranscript K n u).run.2 ≤ n * (c + 2 * p) := by
  induction n with
  | zero =>
    rw [countedCategoricalTranscript, run_pure]
    exact Nat.zero_le _
  | succ n ih =>
    let h := (countedCategoricalTranscript K n (Fin.init u)).run.1
    let w := (K n h).run.1
    have h₀ := ih (by omega : n ≤ k) (Fin.init u)
    have h₁ := hK n (by omega : n < k) h
    have h₂ := countedCategorical_cost (fun a : Fin p ↦ w[a.val]) (u (Fin.last n))
    simp only [countedCategoricalTranscript, run_bind, run_pure]
    change Multiplicative.toAdd (countedCategoricalTranscript K n (Fin.init u)).run.2 +
        (Multiplicative.toAdd (K n h).run.2 +
          (Multiplicative.toAdd (countedCategorical (fun a : Fin p ↦ w[a.val]) (u (Fin.last n))).run.2
            + 0)) ≤ (n + 1) * (c + 2 * p)
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Execution

section SparseBudget

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Compute the actual sparse conditional vector at the sites already
sampled and the next site in the prescribed order. -/
def orderedSharpSparseConditionalArithmetic {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r n : ℕ) (h : Fin n → Fin p) : Arithmetic (Vector ℝ p) :=
  if hn : n < k then
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    bornSharpConditionalArithmetic A (reportedSites next)
      (fun a ↦ sharpOrderedLabels next (Fin.snoc h a)) r
  else pure (Vector.ofFn fun _ ↦ (p : ℝ)⁻¹)

/-- Run the sparse sampler on one independent uniform input per requested
site. Arithmetic includes the categorical decisions. -/
def countedSharpSparseTranscript {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r : ℕ) (u : Fin k → unitInterval) :
    Arithmetic (Fin k → Fin p) :=
  countedCategoricalTranscript (orderedSharpSparseConditionalArithmetic A e r) k u

/-- Executing the counted adaptive sampler with independent uniform draws
produces the very transcript measured in the sparse Born TV bound. -/
theorem countedSharpSparseTranscript_law {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r : ℕ) (h : Fin k → Fin p) (hD : D ≠ 0)
    {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ j j' : Fin k, j ≠ j' → σ ≤ (torusGraph L L).dist (e j) (e j'))
    (hpos : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) :
    let P := fun i g ↦ normalizedMass (sharpSparseOrderedWeight A e r i g)
    (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
      {u | (countedSharpSparseTranscript A e r u).run.1 = h} =
        ENNReal.ofReal (transcript P k h) := by
  intro P
  have hW (n : ℕ) (g : Fin n → Fin p) (a : Fin p) : 0 < sharpSparseOrderedWeight A e r n g a := by
    unfold sharpSparseOrderedWeight
    split
    · exact bornSharpSparseOrderedEstimate_pos A _ _ _ (hpos _ _)
    · exact zero_lt_one
  have hK (n : ℕ) (hn : n < k) (g : Fin n → Fin p) :
      (orderedSharpSparseConditionalArithmetic A e r n g).run.1 = Vector.ofFn (P n g) := by
    rw [orderedSharpSparseConditionalArithmetic, dite_eq_left hn]
    exact congrArg Prod.fst (run_sharpSparseOrderedConditional A hD e ⟨n, hn⟩ g r hσ hsep hpos)
  have hEq : {u | (countedSharpSparseTranscript A e r u).run.1 = h} =
      {u | categoricalTranscript P k u = h} := by
    ext u
    change ((countedCategoricalTranscript (orderedSharpSparseConditionalArithmetic A e r) k u).run.1 = h) ↔ _
    rw [countedCategoricalTranscript_value _ P k hK k le_rfl]
    rfl
  rw [hEq, categoricalTranscript_law P
    (fun i g a ↦ (SequentialSampling.normalizedMass_pos _ (hW i g) a).le)
    (fun i g ↦ SequentialSampling.sum_normalizedMass _ (hW i g))]

/-- Total work of one adaptive sparse sample, uniformly over all tensors
and draws, including histories with vanishing partial contractions. -/
theorem countedSharpSparseTranscript_cost {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r : ℕ) (u : Fin k → unitInterval) (hD : 2 ≤ D) :
    Multiplicative.toAdd (countedSharpSparseTranscript A e r u).run.2 ≤
      k * p * (L * L) * ((6 * p + 26) * D ^ (16 * r + 48)) := by
  let N := L * L
  let B := D ^ (16 * r + 48)
  let c := p * (N * ((6 * p + 22) * B) + 2)
  have hK (n : ℕ) (hn : n < k) (h : Fin n → Fin p) :
      Multiplicative.toAdd (orderedSharpSparseConditionalArithmetic A e r n h).run.2 ≤ c := by
    rw [orderedSharpSparseConditionalArithmetic, dite_eq_left hn]
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    let H := reportedSites next
    let y (a : Fin p) := sharpOrderedLabels next (Fin.snoc h a)
    let w (a : Fin p) := bornSharpSparseOrderedArithmetic A H (y a) r
    have hs := run_countedNormalizedWeights w (fun a ↦ (w a).run.1)
      (bornSharpSparseOrderedCount H D p r) fun a ↦
        Prod.ext rfl (congrArg Multiplicative.ofAdd
          ((Circuit.sparseWeight_spec (by omega : D ≠ 0) H (y a) r).1 A))
    change (countedNormalizedWeights w).run.2.toAdd ≤ c
    rw [hs]
    exact Nat.mul_le_mul_left p (Nat.add_le_add_right (bornSharpSparseOrderedCount_le (p := p) H hD r) 2)
  have h₀ := countedCategoricalTranscript_cost (orderedSharpSparseConditionalArithmetic A e r) k c hK
    k le_rfl u
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hN : 1 ≤ N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hNB : 1 ≤ N * B := Nat.mul_pos hN hB
  have hc : c + 2 * p ≤ p * N * ((6 * p + 26) * B) := by
    calc
      _ = p * (N * ((6 * p + 22) * B) + 4) := by dsimp [c]; ring
      _ ≤ p * (N * ((6 * p + 22) * B) + 4 * (N * B)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 4 hNB) _)
      _ = _ := by ring
  exact h₀.trans ((Nat.mul_le_mul_left k hc).trans_eq (by simp only [N, B]; ring))

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p] in
/-- The logarithmic-radius prefactor is bounded by the manuscript's
geometric-shell prefactor, normalized to be at least one. -/
theorem sharpSparseRadiusFactor_le {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    prefixRadiusFactor C (-Real.log θ) ≤ max 1 (24 * C / (1 - θ) ^ 2) := by
  let d := 1 - θ
  let β := -Real.log θ
  have hd : 0 < d := sub_pos.mpr hθ₁
  have hd₁ : d ≤ 1 := sub_le_self _ hθ.le
  have hβ : d ≤ β := by
    have h := Real.log_le_sub_one_of_pos hθ
    dsimp only [d, β]
    linarith only [h]
  have he : 1 ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hd₂ : d ^ 2 ≤ d := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hd₁ hd.le
  have hden : d ^ 2 ≤ Real.exp 1 * β := hd₂.trans (hβ.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (hd.le.trans hβ)))
  have h₄ : (4 : ℝ) ≤ 4 / d ^ 2 := by
    apply (le_div_iff₀ (pow_pos hd _)).2
    have hm := mul_le_mul_of_nonneg_left (hd₂.trans hd₁) (by norm_num : (0 : ℝ) ≤ 4)
    simpa only [mul_one] using hm
  have h₈ : (8 : ℝ) / (Real.exp 1 * β) ≤ 8 / d ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hd _) hden
  have hsum : 2 * C * (4 + 8 / (Real.exp 1 * β)) ≤ 24 * C / d ^ 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add h₄ h₈) (by positivity)).trans_eq (by ring)
  exact max_le_max le_rfl hsum

/-- Concrete monomial cost of an entire sample at the verified radius.
The factor `k p L²` is the number of local estimates; the ordered-pair
correction only doubles the logarithmic-radius exponent. -/
theorem countedSharpSparseTranscript_polynomial {k : ℕ} (hk : 0 < k) (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (u : Fin k → unitInterval) (hD : 2 ≤ D)
    {C θ ε η : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let r := sharpSparseSamplingRadius L p k C θ ε η
    let β := -Real.log θ
    let a := 64 * Real.log D / β
    let C₁ := max 1 (24 * C / (1 - θ) ^ 2)
    (((Multiplicative.toAdd (countedSharpSparseTranscript A e r u).run.2) : ℕ) : ℝ) ≤
      (6 * (p : ℝ) + 26) * (D : ℝ) ^ (64 : ℕ) * C₁ ^ a *
        ((k * p * (L * L) : ℕ) : ℝ) * (((k * p * (L * L) : ℕ) : ℝ) / (ε * η)) ^ a := by
  intro r β a C₁
  let X := ((k * p * (L * L) : ℕ) : ℝ) / (ε * η)
  let F := prefixRadiusFactor C β
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hθ hθ₁)
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hD₀ : 0 < (D : ℝ) := zero_lt_one.trans_le hD₁
  have hF : 1 ≤ F := le_max_left _ _
  have hN : 0 < (k * p * (L * L) : ℕ) :=
    Nat.mul_pos (Nat.mul_pos hk (NeZero.pos p)) (Nat.mul_pos (NeZero.pos L) (NeZero.pos L))
  have hX : 0 < X := div_pos (by exact_mod_cast hN) (mul_pos hε hη)
  have hRad : (r : ℝ) ≤ 1 + 4 / β * Real.log (F * X) := by
    simpa only [r, F, X, β, mul_div_assoc] using
      sharpSparseSamplingRadius_le_log (L := L) hk (NeZero.pos p) hC hθ hθ₁ hε hε₁ hη hη₁
  have hCast : ((16 * r + 48 : ℕ) : ℝ) ≤ 64 + (64 / β) * Real.log (F * X) := by
    push_cast
    calc
      _ ≤ 16 * (1 + 4 / β * Real.log (F * X)) + 48 := by
        have h := mul_le_mul_of_nonneg_left hRad (by norm_num : (0 : ℝ) ≤ 16)
        linarith only [h]
      _ = _ := by ring
  have hPow : (D : ℝ) ^ (16 * r + 48) ≤ (D : ℝ) ^ (64 : ℕ) * (F * X) ^ a := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le hD₁ hCast).trans_eq ?_
    rw [Real.rpow_add hD₀]
    have he : (D : ℝ) ^ (64 / β * Real.log (F * X)) = (F * X) ^ a := by
      rw [Real.rpow_def_of_pos hD₀, Real.rpow_def_of_pos (mul_pos (zero_lt_one.trans_le hF) hX)]
      congr 1
      dsimp only [a]
      ring
    rw [he]
    norm_cast
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hD₁)) hβ.le
  have hFC : F ≤ C₁ := sharpSparseRadiusFactor_le hC.le hθ hθ₁
  have hTotal := countedSharpSparseTranscript_cost A e r u hD
  calc
    _ ≤ ((k * p * (L * L) * ((6 * p + 26) * D ^ (16 * r + 48)) : ℕ) : ℝ) := by
      exact_mod_cast hTotal
    _ ≤ ((k * p * (L * L) : ℕ) : ℝ) * ((6 * (p : ℝ) + 26) * ((D : ℝ) ^ (64 : ℕ) * (F * X) ^ a)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
      gcongr
    _ ≤ _ := by
      rw [Real.mul_rpow (zero_le_one.trans hF) hX.le]
      calc
        _ ≤ ((k * p * (L * L) : ℕ) : ℝ) * ((6 * (p : ℝ) + 26) *
            ((D : ℝ) ^ (64 : ℕ) * (C₁ ^ a * X ^ a))) := by
          gcongr
        _ = _ := by ring

end SparseBudget

end PEPSProofs.ReadoutBorn

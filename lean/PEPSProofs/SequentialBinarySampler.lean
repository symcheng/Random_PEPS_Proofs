import PEPSProofs.SequentialSampling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import TNLean.MPS.AreaLaw.ViableSet.BoundarySDP.RationalContractionCost

/-! Sampling a binary transcript with one independent uniform draw at every
step, and counting the work along that execution. -/

open MeasureTheory
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped ENNReal BigOperators

namespace PEPSProofs.SequentialSampling

noncomputable def thresholdBit (p : ℝ) (u : unitInterval) : Fin 2 :=
  if (u : ℝ) < p then 0 else 1

theorem volume_thresholdBit (P : Fin 2 → ℝ) (hp : ∀ a, 0 ≤ P a) (hs : ∑ a, P a = 1)
    (a : Fin 2) : volume {u : unitInterval | thresholdBit (P 0) u = a} = ENNReal.ofReal (P a) := by
  rw [Fin.sum_univ_two] at hs
  let p : unitInterval := ⟨P 0, hp 0, by linarith only [hp 1, hs]⟩
  fin_cases a
  · have h : {u : unitInterval | thresholdBit (P 0) u = 0} = Set.Iio p := by
      ext u
      change ((if (u : ℝ) < P 0 then (0 : Fin 2) else 1) = 0) ↔ (u : ℝ) < P 0
      by_cases hu : (u : ℝ) < P 0 <;> simp [hu]
    change volume {u : unitInterval | thresholdBit (P 0) u = 0} = ENNReal.ofReal (P 0)
    rw [h, unitInterval.volume_Iio]
  · have h : {u : unitInterval | thresholdBit (P 0) u = 1} = Set.Ici p := by
      ext u
      change ((if (u : ℝ) < P 0 then (0 : Fin 2) else 1) = 1) ↔ P 0 ≤ (u : ℝ)
      by_cases hu : (u : ℝ) < P 0 <;> simp [hu, not_le.mpr, le_of_not_gt]
    change volume {u : unitInterval | thresholdBit (P 0) u = 1} = ENNReal.ofReal (P 1)
    rw [h, unitInterval.volume_Ici]
    change ENNReal.ofReal (1 - P 0) = ENNReal.ofReal (P 1)
    rw [show 1 - P 0 = P 1 by linarith only [hs]]

noncomputable def thresholdTranscript (K : ∀ n : ℕ, (Fin n → Fin 2) → ℝ) :
    (n : ℕ) → (Fin n → unitInterval) → (Fin n → Fin 2)
  | 0, _ => Fin.elim0
  | n + 1, u =>
    let h := thresholdTranscript K n (Fin.init u)
    Fin.snoc h (thresholdBit (K n h) (u (Fin.last n)))

private noncomputable def transcriptBox (K : ∀ n : ℕ, (Fin n → Fin 2) → ℝ) :
    (n : ℕ) → (Fin n → Fin 2) → (Fin n → Set unitInterval)
  | 0, _ => Fin.elim0
  | n + 1, h => Fin.snoc (transcriptBox K n (Fin.init h))
      {u | thresholdBit (K n (Fin.init h)) u = h (Fin.last n)}

/-- Conditioning on a specified transcript fixes one acceptance set per
independent input coordinate. -/
private theorem thresholdTranscript_preimage (K : ∀ n : ℕ, (Fin n → Fin 2) → ℝ)
    (n : ℕ) (h : Fin n → Fin 2) :
    {u | thresholdTranscript K n u = h} = Set.pi Set.univ (transcriptBox K n h) := by
  induction n with
  | zero => ext u; simp [thresholdTranscript, Subsingleton.elim (Fin.elim0 : Fin 0 → Fin 2) h]
  | succ n ih =>
    ext u
    change Fin.snoc _ _ = h ↔ _
    nth_rewrite 1 [← Fin.snoc_init_self h]
    rw [Fin.snoc_inj]
    have hr : thresholdTranscript K n (Fin.init u) = Fin.init h ↔
        ∀ i, (Fin.init u) i ∈ transcriptBox K n (Fin.init h) i := by
      simpa only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        using Set.ext_iff.mp (ih (Fin.init h)) (Fin.init u)
    simp only [transcriptBox, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_iff_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hb⟩
      exact ⟨hp ▸ hb, hr.mp hp⟩
    · rintro ⟨hb, hp⟩
      exact ⟨hr.mpr hp, (hr.mpr hp).symm ▸ hb⟩

private theorem transcriptBox_mass (P : ∀ n : ℕ, (Fin n → Fin 2) → Fin 2 → ℝ)
    (hp : ∀ n h a, 0 ≤ P n h a) (hs : ∀ n h, ∑ a, P n h a = 1)
    (n : ℕ) (h : Fin n → Fin 2) :
    (∏ i, volume (transcriptBox (fun j s ↦ P j s 0) n h i)) = ENNReal.ofReal (transcript P n h) := by
  induction n with
  | zero => simp [transcript]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [transcriptBox, Fin.snoc_castSucc, Fin.snoc_last, ih, volume_thresholdBit _ (hp _ _) (hs _ _),
      transcript, ENNReal.ofReal_mul (transcript_nonneg P hp n (Fin.init h))]

/-- The actual output law of independent uniform inputs is the product of
the successive conditional masses under the resulting history. -/
theorem thresholdTranscript_law (P : ∀ n : ℕ, (Fin n → Fin 2) → Fin 2 → ℝ)
    (hp : ∀ n h a, 0 ≤ P n h a) (hs : ∀ n h, ∑ a, P n h a = 1)
    (n : ℕ) (h : Fin n → Fin 2) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))
      {u | thresholdTranscript (fun j s ↦ P j s 0) n u = h} = ENNReal.ofReal (transcript P n h) := by
  rw [thresholdTranscript_preimage, Measure.pi_pi, transcriptBox_mass _ hp hs]

/-- Execute the same sampler with a scalar-arithmetic program for each
threshold and one charged comparison per draw. -/
noncomputable def countedThresholdTranscript (K : ∀ n : ℕ, (Fin n → Fin 2) → Arithmetic ℝ) :
    (n : ℕ) → (Fin n → unitInterval) → Arithmetic (Fin n → Fin 2)
  | 0, _ => pure Fin.elim0
  | n + 1, u => do
    let h ← countedThresholdTranscript K n (Fin.init u)
    let p ← K n h
    WriterT.mk (Fin.snoc h (thresholdBit p (u (Fin.last n))), Multiplicative.ofAdd 1)

theorem run_countedThresholdTranscript (K : ∀ n : ℕ, (Fin n → Fin 2) → Arithmetic ℝ)
    (P : ∀ n : ℕ, (Fin n → Fin 2) → ℝ) (k c : ℕ)
    (hK : ∀ n < k, ∀ h, (K n h).run = (P n h, Multiplicative.ofAdd c))
    (n : ℕ) (hn : n ≤ k) (u : Fin n → unitInterval) :
    (countedThresholdTranscript K n u).run =
      (thresholdTranscript P n u, Multiplicative.ofAdd (n * (c + 1))) := by
  induction n with
  | zero => simp only [countedThresholdTranscript, thresholdTranscript, run_pure, Nat.zero_mul]
  | succ n ih =>
    simp only [countedThresholdTranscript, thresholdTranscript, run_bind, ih (by omega : n ≤ k),
      hK n (by omega : n < k), WriterT.run_mk]
    congr 1
    change n * (c + 1) + (c + 1) = (n + 1) * (c + 1)
    rw [Nat.add_mul, Nat.one_mul]

end PEPSProofs.SequentialSampling

import PEPSProofs.ReadoutSamplingHistory
import PEPSProofs.ReadoutDeletionTrivialStep
import PEPSProofs.SequentialSampling

/-! Composition of the one-step bound for actual noisy Born conditionals. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (transcript transcript_snoc finiteTV finiteTV_transcript_le)

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The report sites preceding step `i` in the chosen order. -/
def orderedPrefix {k : ℕ} (e : Fin k ↪ V) (i : Fin k) : Fin i.val ↪ V :=
  (Fin.castLEEmb i.isLt.le).trans e

omit [LinearOrder V] [Fintype V] in
theorem orderedPrefix_fresh {k : ℕ} (e : Fin k ↪ V) (i : Fin k) :
    e i ∉ reportedSites (orderedPrefix e i) := by
  intro hi
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
  exact j.isLt.ne (congrArg Fin.val (e.injective hj))

/-- The sequential sampler at the requested regions. Steps after the
prescribed order are immaterial and use the uniform binary law. -/
def orderedReadoutKernel {k : ℕ} (A : SiteRows G D 2) (q : ℝ) (e : Fin k ↪ V)
    (regions : Fin k → Finset V) (n : ℕ) (h : Fin n → Fin 2) (a : Fin 2) : ℝ :=
  if hn : n < k then
    conditionalReport A q (orderedReport (orderedPrefix e ⟨n, hn⟩) h) (regions ⟨n, hn⟩) (e ⟨n, hn⟩) a
  else 1 / 2

theorem orderedReadoutKernel_nonneg {k : ℕ} (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (e : Fin k ↪ V) (regions : Fin k → Finset V)
    (n : ℕ) (h : Fin n → Fin 2) (a : Fin 2) :
    0 ≤ orderedReadoutKernel A q e regions n h a := by
  unfold orderedReadoutKernel
  split
  · unfold conditionalReport
    split
    · norm_num
    · apply div_nonneg (contraction_nonneg A hq hq₁ _ _)
      exact mul_nonneg (by norm_num) (contraction_nonneg A hq hq₁ _ _)
  · norm_num

theorem sum_orderedReadoutKernel {k : ℕ} (A : SiteRows G D 2) (q : ℝ) (e : Fin k ↪ V)
    (regions : Fin k → Finset V) (n : ℕ) (h : Fin n → Fin 2) :
    ∑ a, orderedReadoutKernel A q e regions n h a = 1 := by
  by_cases hn : n < k
  · simp only [orderedReadoutKernel, dite_eq_left hn]
    exact sum_conditionalReport A q _ _ _ (orderedReport_eq_none _ _ (orderedPrefix_fresh e ⟨n, hn⟩))
  · norm_num [orderedReadoutKernel, hn, Fin.sum_univ_two]

/-- With the full torus at each step, the transition law recovers the actual
noisy Born marginal of every prefix. -/
theorem transcript_orderedReadout_full {k : ℕ} (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin k ↪ V)
    (hpos : ∀ r : V → Option (Fin 2), 0 < contraction A q r Finset.univ)
    (n : ℕ) (hn : n ≤ k) (h : Fin n → Fin 2) :
    transcript (orderedReadoutKernel A q e (fun _ ↦ Finset.univ)) n h =
      orderedHistoryProbability A q ((Fin.castLEEmb hn).trans e) h := by
  induction n with
  | zero =>
    rw [orderedHistoryProbability_eq_contraction A hq hq₁ hD]
    have he : orderedReport ((Fin.castLEEmb hn).trans e) h = fun _ ↦ none := by
      funext v
      apply orderedReport_eq_none
      intro ha
      obtain ⟨i, _, _⟩ := Finset.mem_map.mp ha
      exact Fin.elim0 i
    simp only [transcript, he, pow_zero, one_mul, div_self (hpos _).ne']
  | succ n ih =>
    have hn' : n < k := Nat.lt_of_succ_le hn
    rw [← Fin.snoc_init_self h, transcript_snoc, ih hn'.le, orderedReadoutKernel, dite_eq_left hn',
      orderedHistoryProbability_snoc A hq hq₁ hD _ _ _ hpos]
    rfl

/-- Input-wise total variation of the complete transcript, bounded by the
one-step errors averaged under the exact noisy Born histories. -/
theorem orderedReadout_tv_le {k : ℕ} (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin k ↪ V)
    (regions : Fin k → Finset V)
    (hpos : ∀ r : V → Option (Fin 2), 0 < contraction A q r Finset.univ) :
    finiteTV (orderedHistoryProbability A q e) (transcript (orderedReadoutKernel A q e regions) k) ≤
      ∑ i : Fin k, stepError A q (reportedSites (orderedPrefix e i)) (regions i) (e i) := by
  let P := orderedReadoutKernel A q e (fun _ ↦ Finset.univ)
  let Q := orderedReadoutKernel A q e regions
  have h := finiteTV_transcript_le P Q (orderedReadoutKernel_nonneg A hq hq₁ e _)
    (orderedReadoutKernel_nonneg A hq hq₁ e _) (sum_orderedReadoutKernel A q e regions) k
  let cost (n : ℕ) := ∑ h, transcript P n h * finiteTV (P n h) (Q n h)
  have hr : (∑ n ∈ Finset.range k, if hn : n < k then cost (⟨n, hn⟩ : Fin k) else 0) =
      ∑ n ∈ Finset.range k, cost n :=
    Finset.sum_congr rfl fun n hn ↦ dite_eq_left (Finset.mem_range.mp hn)
  change _ ≤ ∑ n ∈ Finset.range k, cost n at h
  rw [← hr, ← Finset.sum_fin_eq_sum_range (fun i : Fin k ↦ cost i)] at h
  have hExact : transcript P k = orderedHistoryProbability A q e := by
    funext s
    exact transcript_orderedReadout_full A hq hq₁ hD e hpos k le_rfl s
  rw [hExact] at h
  refine h.trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply le_of_eq
  let t := reportedSitesEquiv (orderedPrefix e i)
  let relabel := Equiv.arrowCongr t (Equiv.refl (Fin 2))
  unfold stepError
  apply Fintype.sum_equiv relabel
  intro s
  rw [transcript_orderedReadout_full A hq hq₁ hD e hpos i i.isLt.le]
  simp only [P, Q, finiteTV, totalVariation, orderedReadoutKernel, dite_eq_left i.isLt]
  rfl

end PEPSProofs.ReadoutBorn

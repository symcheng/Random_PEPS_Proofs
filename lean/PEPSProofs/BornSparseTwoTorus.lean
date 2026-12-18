import PEPSProofs.BornSparseSamplingBudget
import PEPSProofs.TorusSmall
import PEPSProofs.GaussianMultilinear

/-! Exact Born sampling on the native torus with one or two sites per axis.
The contraction uses labelled bonds, including parallel bonds and self-bonds. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure run_vectorOfFnM)
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

namespace PEPSProofs

private theorem nativeGaussian_coordinate_delta {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) :
    ∃ d : Sample I, ∀ i : I, coordinate i d = if i = i₀ then 1 else 0 := by
  classical
  let d : Sample I :=
    WithLp.toLp 2 (fun i : I × Fin 2 ↦ if i = (i₀, 0) then Real.sqrt 2 else 0)
  refine ⟨d, fun i ↦ ?_⟩
  have hSqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hi : i = i₀
  · subst i
    rw [coordinate_apply]
    norm_num [d, PiLp.toLp_apply, hSqrt]
  · rw [coordinate_apply]
    simp [d, hi]

set_option maxHeartbeats 1000000 in
private theorem nativeGaussian_torus_zero_amplitude_ae {L D p : ℕ} [NeZero L]
    (a₀ : Fin D) (s₀ : Fin p) :
    ∀ᵐ x ∂nativeTorusLaw L D p,
      torusBondNetwork (fun v ↦ nativeTorusGaussianRows x v s₀) 1 1 ≠ 0 := by
  classical
  let V := TorusVertex L L
  let J := (V → Fin D) × (V → Fin D)
  let I := Fin p × TorusLegs (Fin D)
  let idx (q : J) (v : V) : I :=
    (s₀, (q.2 v, q.1 v, q.2 (v.1, v.2 - 1), q.1 (v.1 - 1, v.2)))
  let i₀ : I := (s₀, (a₀, a₀, a₀, a₀))
  let q₀ : J := (fun _ ↦ a₀, fun _ ↦ a₀)
  obtain ⟨d, hCoord⟩ := nativeGaussian_coordinate_delta i₀
  have hWitness : (∑ q : J, ∏ v : V, coordinate (idx q v) d) = 1 := by
    rw [Finset.sum_eq_single q₀]
    · apply Finset.prod_eq_one
      intro v _
      rw [hCoord, ite_eq_left (rfl : idx q₀ v = i₀)]
    · intro q _ hq
      have hV : ∃ v : V, idx q v ≠ i₀ := by
        by_contra! h
        apply hq
        refine Prod.ext (funext ?_) (funext ?_)
        · intro v
          exact congrArg (fun i : I ↦ i.2.2.1) (h v)
        · intro v
          exact congrArg (fun i : I ↦ i.2.1) (h v)
      obtain ⟨v, hv⟩ := hV
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hCoord, ite_eq_right hv])
    · simp
  have hAE : ∀ᵐ x : V → Sample I ∂Measure.pi (fun _ : V ↦ law I),
      (∑ q : J, ∏ v : V, coordinate (idx q v) (x v)) ≠ 0 :=
    by
      simpa only [Finset.mem_univ, ite_true, one_mul, zero_add] using
        gaussian_partial_multilinear_nonzero idx d 0 1 one_ne_zero Finset.univ
          (hWitness.trans_ne one_ne_zero)
  change ∀ᵐ x : V → Sample I ∂Measure.pi (fun _ : V ↦ law I), _
  filter_upwards [hAE] with x hx
  rw [torusBondNetwork_one, ← Fintype.sum_prod_type']
  exact hx

/-- The labelled native torus norm is positive almost surely at every
positive side length, including self-bonds and parallel bonds. -/
theorem nativeTorusSquaredNorm_ae_pos {L D p : ℕ} [NeZero L] (hD : 0 < D) (hp : 0 < p) :
    ∀ᵐ x ∂nativeTorusLaw L D p, 0 < nativeTorusSquaredNorm (nativeTorusGaussianRows x) := by
  classical
  let s₀ : Fin p := ⟨0, hp⟩
  let σ : TorusVertex L L → Fin p := fun _ ↦ s₀
  filter_upwards [nativeGaussian_torus_zero_amplitude_ae (L := L) (⟨0, hD⟩ : Fin D) s₀] with x hx
  unfold nativeTorusSquaredNorm
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hx)
    (Finset.single_le_sum (f := fun τ : TorusVertex L L → Fin p ↦
      Complex.normSq (torusBondNetwork (fun v ↦ nativeTorusGaussianRows x v (τ v)) 1 1))
      (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ σ))

theorem measurable_nativeTorusSquaredNorm_gaussianRows {L D p : ℕ} [NeZero L] :
    Measurable (fun x : nativeTorusSamples L D p ↦ nativeTorusSquaredNorm (nativeTorusGaussianRows x)) := by
  unfold nativeTorusSquaredNorm
  refine Finset.measurable_fun_sum _ fun σ _ ↦ Complex.continuous_normSq.measurable.comp ?_
  simp only [torusBondNetwork_one]
  refine Finset.measurable_fun_sum _ fun hb _ ↦ Finset.measurable_fun_sum _ fun vb _ ↦
    Finset.measurable_fun_prod _ fun v _ ↦ ?_
  unfold nativeTorusGaussianRows
  apply Measurable.comp _ (measurable_pi_apply v)
  unfold linearField realField
  fun_prop

end PEPSProofs

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV transcript)

variable {L D p : ℕ} [NeZero L]

private def nativeCoefficientWeight (A : NativeTorusRows L D p)
    (σ : TorusVertex L L → Fin p) : ℝ :=
  Complex.normSq (torusBondNetwork (fun v ↦ A v (σ v)) 1 1)

/-- Unnormalized mass of the full native configurations agreeing with a history. -/
def nativeBornHistoryWeight (A : NativeTorusRows L D p) {n : ℕ}
    (sites : Fin n → TorusVertex L L) (h : Fin n → Fin p) : ℝ :=
  ∑ σ : TorusVertex L L → Fin p,
    if ∀ i, σ (sites i) = h i then nativeCoefficientWeight A σ else 0

private theorem nativeBornHistoryWeight_nonneg (A : NativeTorusRows L D p) {n : ℕ}
    (sites : Fin n → TorusVertex L L) (h : Fin n → Fin p) :
    0 ≤ nativeBornHistoryWeight A sites h := by
  unfold nativeBornHistoryWeight
  exact Finset.sum_nonneg fun σ _ ↦ by
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- Set incompatible physical rows to zero, keeping all virtual labels. -/
private def restrictNativeRows (A : NativeTorusRows L D p) {n : ℕ}
    (sites : Fin n → TorusVertex L L) (h : Fin n → Fin p) : NativeTorusRows L D p :=
  fun v s q ↦ if ∀ i, sites i = v → s = h i then A v s q else 0

private theorem restrictedNativeNorm_eq_weight (A : NativeTorusRows L D p) {n : ℕ}
    (sites : Fin n → TorusVertex L L) (h : Fin n → Fin p) :
    nativeTorusSquaredNorm (restrictNativeRows A sites h) = nativeBornHistoryWeight A sites h := by
  classical
  unfold nativeTorusSquaredNorm nativeBornHistoryWeight
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : ∀ i, σ (sites i) = h i
  · rw [ite_eq_left hσ]
    congr 1
    congr 1
    funext v q
    exact ite_eq_left fun i hi ↦ hi ▸ hσ i
  · rw [ite_eq_right hσ]
    push Not at hσ
    obtain ⟨i, hi⟩ := hσ
    have hz : ∀ q, restrictNativeRows A sites h (sites i) (σ (sites i)) q = 0 := by
      intro q
      exact ite_eq_right fun hs ↦ hi (hs i rfl)
    rw [torusBondNetwork_one]
    have hsum : ∀ hb vb : TorusVertex L L → Fin D,
        (∏ v, restrictNativeRows A sites h v (σ v)
          (vb v, hb v, vb (v.1, v.2 - 1), hb (v.1 - 1, v.2))) = 0 := by
      intro hb vb
      exact Finset.prod_eq_zero (Finset.mem_univ (sites i)) (hz _)
    simp only [hsum, Finset.sum_const_zero, map_zero]

private theorem sum_nativeBornHistoryWeight_snoc {n : ℕ} (A : NativeTorusRows L D p)
    (sites : Fin n → TorusVertex L L) (h : Fin n → Fin p) (v : TorusVertex L L) :
    ∑ a, nativeBornHistoryWeight A (Fin.snoc sites v) (Fin.snoc h a) =
      nativeBornHistoryWeight A sites h := by
  classical
  unfold nativeBornHistoryWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Fin.forall_iff_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ite_and]
  by_cases hσ : ∀ i, σ (sites i) = h i
  · simp only [hσ, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [hσ, ite_false, ite_self, Finset.sum_const_zero]

def normalizeNativeWeights (w : Fin p → ℝ) (a : Fin p) : ℝ :=
  let total := ∑ j, w j
  if total = 0 then (p : ℝ)⁻¹ else w a / total

private theorem normalizeNativeWeights_nonneg (w : Fin p → ℝ) (hw : ∀ a, 0 ≤ w a)
    (a : Fin p) : 0 ≤ normalizeNativeWeights w a := by
  dsimp only [normalizeNativeWeights]
  split
  · positivity
  · exact div_nonneg (hw a) (Finset.sum_nonneg fun b _ ↦ hw b)

private theorem sum_normalizeNativeWeights [NeZero p] (w : Fin p → ℝ) :
    ∑ a, normalizeNativeWeights w a = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  by_cases h : (∑ a, w a) = 0
  · simp [normalizeNativeWeights, h, hp]
  · simp [normalizeNativeWeights, h, ← Finset.sum_div]

private def nativeOrderedSites {k n : ℕ} (e : Fin k ↪ TorusVertex L L) (hn : n ≤ k) :
    Fin n → TorusVertex L L := fun i ↦ e (i.castLE hn)

omit [NeZero L] in
private theorem nativeOrderedSites_snoc {k n : ℕ} (e : Fin k ↪ TorusVertex L L) (hn : n < k) :
    nativeOrderedSites e (Nat.succ_le_of_lt hn) =
      Fin.snoc (nativeOrderedSites e (Nat.le_of_lt hn)) (e ⟨n, hn⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

def nativeExactWeights {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (h : Fin n → Fin p) :
    Fin p → ℝ :=
  if hn : n < k then
    fun a ↦ nativeBornHistoryWeight A (nativeOrderedSites e (Nat.succ_le_of_lt hn)) (Fin.snoc h a)
  else fun _ ↦ 1

def nativeExactKernel {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (h : Fin n → Fin p) : Fin p → ℝ :=
  normalizeNativeWeights (nativeExactWeights A e n h)

private theorem nativeExactKernel_nonneg {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
    0 ≤ nativeExactKernel A e n h a := by
  apply normalizeNativeWeights_nonneg
  intro j
  unfold nativeExactWeights
  split
  · exact nativeBornHistoryWeight_nonneg _ _ _
  · exact zero_le_one

private theorem transcript_nativeExactKernel {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hA : nativeTorusSquaredNorm A ≠ 0)
    (n : ℕ) (hn : n ≤ k) (h : Fin n → Fin p) :
    transcript (nativeExactKernel A e) n h =
      nativeBornHistoryWeight A (nativeOrderedSites e hn) h / nativeTorusSquaredNorm A := by
  induction n with
  | zero =>
    have hzero : nativeBornHistoryWeight A (nativeOrderedSites e hn) h = nativeTorusSquaredNorm A := by
      simp [nativeBornHistoryWeight, nativeTorusSquaredNorm, nativeCoefficientWeight]
    rw [transcript, hzero, div_self hA]
  | succ n ih =>
    let prev := nativeBornHistoryWeight A (nativeOrderedSites e (by omega : n ≤ k)) (Fin.init h)
    let curr := nativeBornHistoryWeight A (nativeOrderedSites e hn) h
    have hlt : n < k := by omega
    have hsum : ∑ a, nativeExactWeights A e n (Fin.init h) a = prev := by
      simp_rw [nativeExactWeights, dite_eq_left hlt, nativeOrderedSites_snoc e hlt]
      exact sum_nativeBornHistoryWeight_snoc A _ _ _
    have hc : nativeExactWeights A e n (Fin.init h) (h (Fin.last n)) = curr := by
      simp only [nativeExactWeights, dite_eq_left hlt, Fin.snoc_init_self, curr]
    change transcript (nativeExactKernel A e) n (Fin.init h) *
      nativeExactKernel A e n (Fin.init h) (h (Fin.last n)) = curr / nativeTorusSquaredNorm A
    rw [ih (by omega), nativeExactKernel, normalizeNativeWeights, hsum, hc]
    change prev / nativeTorusSquaredNorm A * (if prev = 0 then (p : ℝ)⁻¹ else curr / prev) =
      curr / nativeTorusSquaredNorm A
    by_cases hp : prev = 0
    · have hnonneg : ∀ a, 0 ≤ nativeExactWeights A e n (Fin.init h) a := by
        intro a
        simp only [nativeExactWeights, dite_eq_left hlt]
        exact nativeBornHistoryWeight_nonneg _ _ _
      have hle : curr ≤ prev := by
        rw [← hc, ← hsum]
        exact Finset.single_le_sum (fun a _ ↦ hnonneg a) (Finset.mem_univ _)
      have hcurr : curr = 0 :=
        le_antisymm (hle.trans_eq hp) (nativeBornHistoryWeight_nonneg _ _ _)
      simp [hp, hcurr]
    · rw [ite_eq_right hp]
      field_simp

abbrev NativePairedLegs (D : ℕ) := TorusLegs (Fin D × Fin D)

def splitNativeLegs (f : Fin D × Fin D → Fin D) (q : NativePairedLegs D) :
    TorusLegs (Fin D) := (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

def nativeGramComponent (A : NativeTorusRows L D p)
    (v : TorusVertex L L) (q : NativePairedLegs D) (s : Fin p) : ℂ :=
  A v s (splitNativeLegs Prod.fst q) * star (A v s (splitNativeLegs Prod.snd q))

private def nativeGramEntry (A : NativeTorusRows L D p)
    (v : TorusVertex L L) (q : NativePairedLegs D) : Arithmetic ((Fin p → ℂ) × ℂ) := do
  let entries ← Vector.ofFnM fun s : Fin p => do
    let bra ← TorusArithmetic.scalarOp (fun z _ => star z)
      (A v s (splitNativeLegs Prod.snd q)) 0
    TorusArithmetic.scalarOp (· * ·) (A v s (splitNativeLegs Prod.fst q)) bra
  let component : Fin p → ℂ := fun s => entries[s.val]
  let total ← TorusArithmetic.dot (fun _ => 1) component
  pure (component, total)

omit [NeZero L] in
private theorem run_nativeGramEntry (A : NativeTorusRows L D p)
    (v : TorusVertex L L) (q : NativePairedLegs D) :
    (nativeGramEntry A v q).run =
      ((nativeGramComponent A v q, ∑ s, nativeGramComponent A v q s),
        Multiplicative.ofAdd (4 * p)) := by
  have hentry (s : Fin p) :
      (do
        let bra ← TorusArithmetic.scalarOp (fun z _ => star z) (A v s (splitNativeLegs Prod.snd q)) 0
        TorusArithmetic.scalarOp (· * ·) (A v s (splitNativeLegs Prod.fst q)) bra : Arithmetic ℂ).run =
      (nativeGramComponent A v q s, Multiplicative.ofAdd 2) := rfl
  have h := run_vectorOfFnM _ _ hentry
  rw [nativeGramEntry, run_bind, h]
  simp only [Vector.getElem_ofFn, run_bind, TorusArithmetic.run_dot, run_pure, one_mul]
  congr 1
  change p * 2 + (2 * p + 0) = 4 * p
  omega

private abbrev NativeGramCache (L D p : ℕ) :=
  TorusVertex L L → NativePairedLegs D → (Fin p → ℂ) × ℂ

private def nativeGramCache (A : NativeTorusRows L D p) : Arithmetic (NativeGramCache L D p) := do
  let site := (Fintype.equivFin (TorusVertex L L)).symm
  let leg := (Fintype.equivFin (NativePairedLegs D)).symm
  let tables ← Vector.ofFnM fun v => Vector.ofFnM fun q => nativeGramEntry A (site v) (leg q)
  pure fun v q => (tables[(site.symm v).val])[(leg.symm q).val]

private theorem run_nativeGramCache (A : NativeTorusRows L D p) :
    (nativeGramCache A).run =
      (fun v q => (nativeGramComponent A v q, ∑ s, nativeGramComponent A v q s),
        Multiplicative.ofAdd ((L * L) * D ^ 8 * (4 * p))) := by
  let site := (Fintype.equivFin (TorusVertex L L)).symm
  let leg := (Fintype.equivFin (NativePairedLegs D)).symm
  have hsite v := run_vectorOfFnM _ _ (fun q => run_nativeGramEntry A (site v) (leg q))
  have hall := run_vectorOfFnM _ _ hsite
  rw [nativeGramCache, run_bind, hall, run_pure]
  congr 1
  · funext v q
    simp [site, leg]
  · simp [TorusVertex, NativePairedLegs, TorusLegs, Fintype.card_prod, Fintype.card_fin]
    ring

def nativeGramOfHistory {n : ℕ} (C : NativeGramCache L D p)
    (sites : Fin n ↪ TorusVertex L L) (h : Fin n → Fin p)
    (v : TorusVertex L L) (q : NativePairedLegs D) : ℂ :=
  if hv : ∃ i, sites i = v then (C v q).1 (h (Classical.choose hv)) else (C v q).2

omit [NeZero L] in
private theorem nativeGramOfHistory_eq {n : ℕ} (A : NativeTorusRows L D p)
    (sites : Fin n ↪ TorusVertex L L) (h : Fin n → Fin p) :
    nativeGramOfHistory (fun v q ↦ (nativeGramComponent A v q, ∑ s, nativeGramComponent A v q s))
      sites h = nativeTorusGram (restrictNativeRows A sites h) := by
  classical
  funext v q
  unfold nativeGramOfHistory
  change _ = ∑ s, restrictNativeRows A sites h v s (splitNativeLegs Prod.fst q) *
    star (restrictNativeRows A sites h v s (splitNativeLegs Prod.snd q))
  by_cases hv : ∃ i, sites i = v
  · rw [dite_eq_left hv]
    let i := Classical.choose hv
    have hi : sites i = v := Classical.choose_spec hv
    have heq (s : Fin p) : (∀ j, sites j = v → s = h j) ↔ s = h i := by
      constructor
      · intro hs
        exact hs i hi
      · intro hs j hj
        rwa [sites.injective (hj.trans hi.symm)]
    simp only [restrictNativeRows, heq, nativeGramComponent]
    let component (s : Fin p) :=
      A v s (splitNativeLegs Prod.fst q) * star (A v s (splitNativeLegs Prod.snd q))
    calc
      component (h i) = ∑ s, if s = h i then component s else 0 := by simp
      _ = _ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s = h i <;> simp [hs, component]
  · rw [dite_eq_right hv]
    have hall (s : Fin p) (q' : TorusLegs (Fin D)) :
        restrictNativeRows A sites h v s q' = A v s q' :=
      ite_eq_left fun j hj ↦ (hv ⟨j, hj⟩).elim
    simp [hall, nativeGramComponent]

def nativeContractionCost (L D : ℕ) : ℕ :=
  L * (L + 3) * ((D * D) ^ L) ^ 3 + (D * D) ^ L

theorem run_nativeHistoryContraction {n : ℕ} (A : NativeTorusRows L D p)
    (e : Fin n ↪ TorusVertex L L) (h : Fin n → Fin p) :
    (TorusArithmetic.periodicContraction
      (nativeGramOfHistory (fun v q ↦ (nativeGramComponent A v q, ∑ s, nativeGramComponent A v q s))
        e h)).run =
      (↑(nativeBornHistoryWeight A e h), Multiplicative.ofAdd (nativeContractionCost L D)) := by
  rw [nativeGramOfHistory_eq A, TorusArithmetic.run_periodicContraction,
    ← nativeTorusSquaredNorm_eq_gram, restrictedNativeNorm_eq_weight]
  simp [nativeContractionCost, TorusSlice, Fintype.card_prod]

private def countedNormalizeNative (w : Fin p → ℂ) : Arithmetic (Vector ℝ p) := do
  let total ← TorusArithmetic.dot (fun _ => 1) w
  let isZero ← WriterT.mk (decide (total.re = 0), Multiplicative.ofAdd 1)
  Vector.ofFnM fun a => WriterT.mk
    ((if isZero then (p : ℝ)⁻¹ else (w a).re / total.re), Multiplicative.ofAdd 1)

private theorem run_countedNormalizeNative (w : Fin p → ℂ) :
    (countedNormalizeNative w).run = (Vector.ofFn (normalizeNativeWeights fun a ↦ (w a).re),
      Multiplicative.ofAdd (3 * p + 1)) := by
  rw [countedNormalizeNative, run_bind, TorusArithmetic.run_dot]
  simp only [one_mul, run_bind, WriterT.run_mk, Complex.re_sum]
  rw [run_vectorOfFnM (c := 1) _ (normalizeNativeWeights fun a ↦ (w a).re)
    (fun a ↦ by simp [normalizeNativeWeights])]
  congr 1
  change 2 * p + (1 + p * 1) = 3 * p + 1
  omega

def nativeExactConditionalArithmetic {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (h : Fin n → Fin p) : Arithmetic (Vector ℝ p) :=
  if hn : n < k then do
    let C ← nativeGramCache A
    let weights ← Vector.ofFnM fun a => TorusArithmetic.periodicContraction
      (nativeGramOfHistory C (sharpOrderedPrefix e (Nat.succ_le_of_lt hn)) (Fin.snoc h a))
    countedNormalizeNative fun a => weights[a.val]
  else pure (Vector.ofFn fun _ => (p : ℝ)⁻¹)

def nativeExactConditionalCost (L D p : ℕ) : ℕ :=
  (L * L) * D ^ 8 * (4 * p) + p * nativeContractionCost L D + (3 * p + 1)

theorem run_nativeExactConditionalArithmetic {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (hn : n < k) (h : Fin n → Fin p) :
    (nativeExactConditionalArithmetic A e n h).run =
      (Vector.ofFn (nativeExactKernel A e n h),
        Multiplicative.ofAdd (nativeExactConditionalCost L D p)) := by
  rw [nativeExactConditionalArithmetic, dite_eq_left hn, run_bind, run_nativeGramCache, run_bind]
  rw [run_vectorOfFnM _ _ (fun a =>
    run_nativeHistoryContraction A (sharpOrderedPrefix e (Nat.succ_le_of_lt hn)) (Fin.snoc h a))]
  simp only [run_countedNormalizeNative, Vector.getElem_ofFn, Complex.ofReal_re, nativeExactKernel,
    nativeExactWeights, dite_eq_left hn]
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd (Nat.add_assoc _ _ _).symm)

variable [NeZero p]

/-- Exact sampler using the paper's native labelled bonds and independent
uniform inputs in the prescribed site order. -/
def countedNativeSmallTorusTranscript {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (u : Fin k → unitInterval) : Arithmetic (Fin k → Fin p) :=
  countedCategoricalTranscript (nativeExactConditionalArithmetic A e) k u

private theorem run_countedNativeSmallTorusTranscript_value {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (hn : n ≤ k) (u : Fin n → unitInterval) :
    (countedCategoricalTranscript (nativeExactConditionalArithmetic A e) n u).run.1 =
      categoricalTranscript (nativeExactKernel A e) n u := by
  induction n with
  | zero => rw [countedCategoricalTranscript, categoricalTranscript, run_pure]
  | succ n ih =>
    simp only [countedCategoricalTranscript, categoricalTranscript, run_bind, run_pure,
      ih (by omega : n ≤ k), run_nativeExactConditionalArithmetic A e n (by omega : n < k),
      Vector.getElem_ofFn]

/-- This is the native Born marginal on the prescribed measured sites. -/
def nativeTorusBornMarginal {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (h : Fin k → Fin p) : ℝ :=
  nativeBornHistoryWeight A e h / nativeTorusSquaredNorm A

/-- For each nonzero input, the law of the actual counted execution matches
the exact Born marginal in the native physical and virtual coordinates. -/
theorem countedNativeSmallTorusTranscript_law {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hA : nativeTorusSquaredNorm A ≠ 0) (h : Fin k → Fin p) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
      {u | (countedNativeSmallTorusTranscript A e u).run.1 = h} =
        ENNReal.ofReal (nativeTorusBornMarginal A e h) := by
  have hset : {u | (countedNativeSmallTorusTranscript A e u).run.1 = h} =
      {u | categoricalTranscript (nativeExactKernel A e) k u = h} := by
    ext u
    simp only [Set.mem_ofPred_eq, countedNativeSmallTorusTranscript,
      run_countedNativeSmallTorusTranscript_value A e k le_rfl]
  rw [hset, categoricalTranscript_law _ (nativeExactKernel_nonneg A e)
    (fun n g => sum_normalizeNativeWeights (nativeExactWeights A e n g)),
    transcript_nativeExactKernel A e hA k le_rfl]
  rfl

private theorem nativeContractionCost_small (hL : L ≤ 2) :
    nativeContractionCost L D ≤ 10 * D ^ 12 + D ^ 4 := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hcases : L = 1 ∨ L = 2 := by omega
  have hpow : (D * D) ^ L ≤ D ^ 4 := by
    rcases eq_or_ne D 0 with rfl | hD
    · simp [zero_pow (Nat.ne_of_gt hpos)]
    · have h := Nat.pow_le_pow_right (n := D * D) (by positivity) hL
      convert h using 1
      ring
  have hrow : L * (L + 3) ≤ 10 := by rcases hcases with rfl | rfl <;> decide
  unfold nativeContractionCost
  calc
    _ ≤ 10 * (D ^ 4) ^ 3 + D ^ 4 := add_le_add
      (Nat.mul_le_mul hrow (Nat.pow_le_pow_left hpow 3)) hpow
    _ = _ := by ring

/-- Bound every exact execution on the one- and two-period torus. The cached
Gram table is shared across all candidate physical outcomes at each draw. -/
theorem countedNativeSmallTorusTranscript_cost {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hL : L ≤ 2) (u : Fin k → unitInterval) :
    (countedNativeSmallTorusTranscript A e u).run.2.toAdd ≤
      k * ((L * L) * D ^ 8 * (4 * p) + p * (10 * D ^ 12 + D ^ 4) + (5 * p + 1)) := by
  have h := countedCategoricalTranscript_cost (nativeExactConditionalArithmetic A e) k
    (nativeExactConditionalCost L D p) (fun n hn g => by
      rw [run_nativeExactConditionalArithmetic A e n hn]
      exact le_rfl) k le_rfl u
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have hc := Nat.mul_le_mul_left p (nativeContractionCost_small (D := D) hL)
  unfold nativeExactConditionalCost
  omega

/-- The physical total variation error is zero on each nonzero native input. -/
theorem countedNativeSmallTorusTranscript_tv {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hA : nativeTorusSquaredNorm A ≠ 0) :
    finiteTV (fun h => ((Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
      {u | (countedNativeSmallTorusTranscript A e u).run.1 = h}).toReal)
      (nativeTorusBornMarginal A e) = 0 := by
  have hp (h : Fin k → Fin p) : 0 ≤ nativeTorusBornMarginal A e h := by
    apply div_nonneg (nativeBornHistoryWeight_nonneg _ _ _)
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [finiteTV, countedNativeSmallTorusTranscript_law A e hA,
    ENNReal.toReal_ofReal (hp _), sub_self, abs_zero, Finset.sum_const_zero, zero_div]

/-- Polynomial bound for the native exact branch with the linear output-size
factor exposed. -/
theorem countedNativeSmallTorusTranscript_cost_monomial {k : ℕ} (A : NativeTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hL : L ≤ 2) (hD : 0 < D) (u : Fin k → unitInterval) :
    (countedNativeSmallTorusTranscript A e u).run.2.toAdd ≤
      21 * k * p * (L * L) * D ^ 12 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : 1 ≤ L * L := Nat.succ_le_of_lt (Nat.mul_pos hLpos hLpos)
  have hD12 : 1 ≤ D ^ 12 := Nat.succ_le_of_lt (pow_pos hD _)
  have hD8 : D ^ 8 ≤ D ^ 12 := Nat.pow_le_pow_right hD (by decide)
  have hD4 : D ^ 4 ≤ D ^ 12 := Nat.pow_le_pow_right hD (by decide)
  let B := p * (L * L) * D ^ 12
  have h1 : (L * L) * D ^ 8 * (4 * p) ≤ 4 * B := by
    calc
      _ ≤ (L * L) * D ^ 12 * (4 * p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD8)
      _ = _ := by dsimp [B]; ring
  have h2 : p * (10 * D ^ 12 + D ^ 4) ≤ 11 * B := by
    calc
      _ ≤ p * (10 * D ^ 12 + D ^ 12) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hD4 _)
      _ = 11 * p * 1 * D ^ 12 := by ring
      _ ≤ _ := by
        rw [show 11 * B = 11 * p * (L * L) * D ^ 12 by dsimp [B]; ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  have h3 : 5 * p + 1 ≤ 6 * B := by
    calc
      _ ≤ 6 * p := by omega
      _ = 6 * p * 1 * 1 := by simp
      _ ≤ _ := by
        rw [show 6 * B = 6 * p * (L * L) * D ^ 12 by dsimp [B]; ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hD12
  calc
    _ ≤ k * ((L * L) * D ^ 8 * (4 * p) + p * (10 * D ^ 12 + D ^ 4) + (5 * p + 1)) :=
      countedNativeSmallTorusTranscript_cost A e hL u
    _ ≤ k * (4 * B + 11 * B + 6 * B) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
    _ = _ := by dsimp [B]; ring

/-- On the original independent Gaussian input, the native exact law and
the arithmetic bound hold together almost surely. -/
theorem countedNativeSmallTorusTranscript_gaussian_ae {k : ℕ}
    (e : Fin k ↪ TorusVertex L L) (hL : L ≤ 2) (hD : 0 < D) :
    ∀ᵐ x ∂nativeTorusLaw L D p,
      (∀ h : Fin k → Fin p,
        (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
          {u | (countedNativeSmallTorusTranscript (nativeTorusGaussianRows x) e u).run.1 = h} =
            ENNReal.ofReal (nativeTorusBornMarginal (nativeTorusGaussianRows x) e h)) ∧
      (∀ u : Fin k → unitInterval,
        (countedNativeSmallTorusTranscript (nativeTorusGaussianRows x) e u).run.2.toAdd ≤
          21 * k * p * (L * L) * D ^ 12) := by
  have hNorm := nativeTorusSquaredNorm_ae_pos (L := L) hD (Nat.pos_of_ne_zero (NeZero.ne p))
  filter_upwards [hNorm] with x hx
  exact ⟨countedNativeSmallTorusTranscript_law (nativeTorusGaussianRows x) e hx.ne',
    countedNativeSmallTorusTranscript_cost_monomial (nativeTorusGaussianRows x) e hL hD⟩

/-- The exact native sampler has total variation error at most any nonnegative
tolerance with probability one under the original Gaussian law. -/
theorem countedNativeSmallTorusTranscript_gaussian_probability {k : ℕ}
    (e : Fin k ↪ TorusVertex L L) (hD : 0 < D) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := nativeTorusLaw L D p
    let Q (x : nativeTorusSamples L D p) (h : Fin k → Fin p) :=
      ((Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
        {u | (countedNativeSmallTorusTranscript (nativeTorusGaussianRows x) e u).run.1 = h}).toReal
    μ.real {x | finiteTV (Q x) (nativeTorusBornMarginal (nativeTorusGaussianRows x) e) ≤ ε} = 1 := by
  intro μ Q
  have hNorm := nativeTorusSquaredNorm_ae_pos (L := L) hD (Nat.pos_of_ne_zero (NeZero.ne p))
  have hEq : {x | finiteTV (Q x) (nativeTorusBornMarginal (nativeTorusGaussianRows x) e) ≤ ε}
      =ᵐ[μ] Set.univ := by
    filter_upwards [hNorm] with x hx
    have htv := countedNativeSmallTorusTranscript_tv (nativeTorusGaussianRows x) e hx.ne'
    change finiteTV (Q x) (nativeTorusBornMarginal (nativeTorusGaussianRows x) e) = 0 at htv
    simp [htv, hε]
  simp [Measure.real, measure_congr hEq]

end PEPSProofs.ReadoutBorn

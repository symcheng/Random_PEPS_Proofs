import PEPSProofs.BornSparseTwoTorus
import PEPSProofs.CircuitNative
import PEPSProofs.CircuitVector

/-! The exact branch of `ext:thm:sampler` uses a single Gram cache for all
candidate outcomes. The circuit works with labelled bonds at every positive
period, including the one- and two-period tori. -/

namespace PEPSProofs.Circuit

open ReadoutBorn
open TNLean.PEPS (TorusVertex torusBondNetwork)

variable {L D p k : ℕ}

private def gramComponents : Set (Wire (NativeTorusRows L D p)) :=
  Set.range (fun i : TorusVertex L L × NativePairedLegs D × Fin p ↦
    fun A ↦ nativeGramComponent A i.1 i.2.1 i.2.2)

private def gramTotals : Set (Wire (NativeTorusRows L D p)) :=
  Set.range (fun i : TorusVertex L L × NativePairedLegs D ↦
    fun A ↦ ∑ s, nativeGramComponent A i.1 i.2 s)

variable [NeZero L]

/-- Cache every physical component with one conjugation and one product,
then sum the cached values once per site and virtual label. -/
private theorem gramCache :
    Builds (nativeRows (L := L) (D := D) (p := p)) (L * L * D ^ 8 * (3 * p))
      (gramComponents ∪ gramTotals) := by
  let Γ := nativeRows (L := L) (D := D) (p := p)
  have entry (v s i) : Cost Γ 0 (fun A ↦ A v s i) := wire ⟨v, s, i, rfl⟩
  have components : Builds Γ (L * L * D ^ 8 * (2 * p)) gramComponents := by
    have t := family (Γ := Γ) (n := 2)
      (fun i : TorusVertex L L × NativePairedLegs D × Fin p ↦
        fun A ↦ nativeGramComponent A i.1 i.2.1 i.2.2)
      (fun i ↦ (entry i.1 i.2.2 (splitNativeLegs Prod.fst i.2.1)).mul
        (entry i.1 i.2.2 (splitNativeLegs Prod.snd i.2.1)).conj)
    refine t.bound (le_of_eq ?_)
    simp only [TorusVertex, NativePairedLegs, TorusLegs, Fintype.card_prod, Fintype.card_fin,
      ZMod.card]
    ring
  have total (i : TorusVertex L L × NativePairedLegs D) :
      Cost (Γ ∪ gramComponents) p (fun A ↦ ∑ s, nativeGramComponent A i.1 i.2 s) := by
    simpa only [Fintype.card_fin, Nat.zero_add, Nat.mul_one] using
      sum (Γ := Γ ∪ gramComponents) (n := 0)
        (fun s A ↦ nativeGramComponent A i.1 i.2 s)
        (fun s ↦ wire (Or.inr ⟨(i.1, i.2, s), rfl⟩))
  have totals := family (fun i : TorusVertex L L × NativePairedLegs D ↦
    fun A : NativeTorusRows L D p ↦ ∑ s, nativeGramComponent A i.1 i.2 s) total
  refine (components.seq ((Builds.read Set.subset_union_right).both totals)).bound (le_of_eq ?_)
  simp only [TorusVertex, NativePairedLegs, TorusLegs, Fintype.card_prod, Fintype.card_fin,
    ZMod.card]
  ring

/-- The pinned rows use a single cached component and the other rows use
the cached total. The history fixes this choice before the input is read. -/
private theorem historyWeightCost (e : Fin k ↪ TorusVertex L L) (h : Fin k → Fin p) :
    RealCost (nativeRows ∪ (gramComponents ∪ gramTotals)) (nativeContractionCost L D)
      (fun A : NativeTorusRows L D p ↦ nativeBornHistoryWeight A e h) := by
  let Γ := nativeRows (L := L) (D := D) (p := p) ∪ (gramComponents ∪ gramTotals)
  let table := fun A : NativeTorusRows L D p ↦ nativeGramOfHistory
    (fun v q ↦ (nativeGramComponent A v q, ∑ s, nativeGramComponent A v q s)) e h
  have read (v q) : Cost Γ 0 (fun A ↦ table A v q) := by
    by_cases hv : ∃ i, e i = v
    · simp only [table, nativeGramOfHistory, dite_eq_left hv]
      exact wire (Or.inr (Or.inl ⟨(v, q, h (Classical.choose hv)), rfl⟩))
    · simp only [table, nativeGramOfHistory, dite_eq_right hv]
      exact wire (Or.inr (Or.inr ⟨(v, q), rfl⟩))
  have contract (A : NativeTorusRows L D p) :
      torusBondNetwork (table A) 1 1 = (nativeBornHistoryWeight A e h : ℂ) := by
    have hr := run_nativeHistoryContraction A e h
    rw [TorusArithmetic.run_periodicContraction] at hr
    exact congrArg Prod.fst hr
  simpa only [contract, TorusSlice, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, nativeContractionCost, RealCost] using periodic (K := Fin D × Fin D) table read

/-- Total division gives the uniform fallback at zero by adding
`(1 - z / z) / p` to each quotient. This correction is computed only once. -/
private theorem normalizeCost {Ω : Type} {Γ : Set (Wire Ω)} (W : Ω → Fin p → ℝ) :
    Builds (Γ ∪ Set.range (fun a : Fin p ↦ fun x ↦ (W x a : ℂ))) (3 * p + 3)
      (Set.range (fun a : Fin p ↦ fun x ↦ (normalizeNativeWeights (W x) a : ℂ))) := by
  let F : Fin p → Wire Ω := fun a x ↦ (W x a : ℂ)
  let z : Ω → ℝ := fun x ↦ ∑ a, W x a
  let u : Ω → ℝ := fun x ↦ (1 - z x / z x) / (p : ℝ)
  let Δ := Γ ∪ Set.range F
  let Λ := Δ ∪ {fun x ↦ (z x : ℂ)}
  let Ξ := Λ ∪ {fun x ↦ (u x : ℂ)}
  have hz : RealCost Δ p z := by
    have h (a : Fin p) : Cost Δ 0 (F a) := wire (Or.inr ⟨a, rfl⟩)
    simpa only [Fintype.card_fin, Nat.zero_add, Nat.mul_one, RealCost, z, Complex.ofReal_sum,
      F] using sum F h
  have hu : RealCost Λ 3 u := by
    have ht : RealCost Λ 0 z := wire (Or.inr rfl)
    have one : RealCost Λ 0 (fun _ ↦ 1) := Builds.const _
    have count : RealCost Λ 0 (fun _ ↦ (p : ℝ)) := Builds.const _
    exact real_div (real_sub one (real_div ht ht)) count
  have result (a : Fin p) : RealCost Ξ 2 (fun x ↦ normalizeNativeWeights (W x) a) := by
    have heq (x : Ω) : normalizeNativeWeights (W x) a = W x a / z x + u x := by
      change (if z x = 0 then (p : ℝ)⁻¹ else W x a / z x) = _
      by_cases hx : z x = 0
      · simp [u, hx, one_div]
      · simp [u, hx]
    have ha : RealCost Ξ 0 (fun x ↦ W x a) := wire (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
    have ht : RealCost Ξ 0 z := wire (Or.inl (Or.inr rfl))
    have hc : RealCost Ξ 0 u := wire (Or.inr rfl)
    simpa only [RealCost, heq, Complex.ofReal_add] using (real_div ha ht).add hc
  have out := family (fun a : Fin p ↦ fun x ↦ (normalizeNativeWeights (W x) a : ℂ)) result
  rw [Fintype.card_fin] at out
  exact (hz.seq (hu.seq out)).bound (by omega)

/-- The reported exact conditional counter pays for all `p` candidates
together, including uniform output on zero-mass histories. The Gram sums
save at least two operations for the shared zero-denominator correction. -/
theorem smallConditional (hD : D ≠ 0) (hp : 2 ≤ p)
    (e : Fin k ↪ TorusVertex L L) (n : ℕ) (hn : n < k) (h : Fin n → Fin p) :
    VectorEval (nativeRows (D := D)) (fun A ↦ nativeExactConditionalArithmetic A e n h) := by
  refine VectorEval.of_run (fun A ↦ nativeExactKernel A e n h) _
    (fun A ↦ run_nativeExactConditionalArithmetic A e n hn h) ?_
  let sites := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let W := fun (A : NativeTorusRows L D p) (a : Fin p) ↦
    nativeBornHistoryWeight A sites (Fin.snoc h a)
  have weights := family (fun a : Fin p ↦ fun A ↦ (W A a : ℂ))
    (fun a ↦ historyWeightCost sites (Fin.snoc h a))
  rw [Fintype.card_fin] at weights
  simp only [nativeExactKernel, nativeExactWeights, dite_eq_left hn]
  refine (gramCache.seq (weights.seq (normalizeCost W))).bound ?_
  have hN : 0 < L * L * D ^ 8 :=
    Nat.mul_pos (Nat.mul_pos (NeZero.pos L) (NeZero.pos L)) (pow_pos (Nat.pos_of_ne_zero hD) 8)
  have slack := hp.trans (Nat.le_mul_of_pos_left p hN)
  unfold nativeExactConditionalCost
  rw [show 4 * p = 3 * p + p by omega, Nat.mul_add (L * L * D ^ 8)]
  omega

end PEPSProofs.Circuit

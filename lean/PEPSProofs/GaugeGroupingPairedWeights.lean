import PEPSProofs.GaugeGroupingTorusProbability

/-! Literal conjugate pairs of the grouped weights, with their signed and absolute totals. -/

open TNLean.PEPS ManyBody
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.GaugeGrouping

variable {I : Type*} [Fintype I]

/-- One representative of each pair of records exchanged by ket–bra conjugacy. -/
abbrev CanonicalRecordPair (I : Type*) [Fintype I] :=
  {x : I × I // Fintype.equivFin I x.1 ≤ Fintype.equivFin I x.2}

private def pairMultiplicity (f : I × I → ℝ) (x : CanonicalRecordPair I) : ℝ := by
  classical
  exact if x.val.1 = x.val.2 then f x.val else f x.val + f x.val

private theorem sum_pairMultiplicity (f : I × I → ℝ) (hf : ∀ x, f x.swap = f x) :
    ∑ x : CanonicalRecordPair I, pairMultiplicity f x = ∑ x, f x := by
  classical
  let rank := Fintype.equivFin I
  let lower := fun x : I × I ↦ rank x.1 ≤ rank x.2
  let strict := fun x : CanonicalRecordPair I ↦ x.val.1 ≠ x.val.2
  let e : {x // ¬ lower x} ≃ {x // strict x} :=
    { toFun := fun x ↦
        ⟨⟨x.val.swap, (lt_of_not_ge x.property).le⟩,
          fun he ↦ x.property (by
            change x.val.2 = x.val.1 at he
            change rank x.val.1 ≤ rank x.val.2
            rw [he])⟩
      invFun := fun x ↦
        ⟨x.val.val.swap, not_le.mpr ((lt_of_le_of_ne x.val.property)
          (fun he ↦ x.property (rank.injective he)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hswap : (∑ x : {x // ¬ lower x}, f x.val) = ∑ x : {x // strict x}, f x.val.val := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ (hf x.val).symm
  have hrest : (∑ x : CanonicalRecordPair I, if strict x then f x.val else 0) =
      ∑ x : {x // strict x}, f x.val.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype strict (fun x ↦ if strict x then f x.val else 0)]
    have hyes (x : {x // strict x}) : (if strict x.val then f x.val.val else 0) = f x.val.val :=
      ite_eq_left x.property
    have hno (x : {x // ¬ strict x}) : (if strict x.val then f x.val.val else 0) = 0 :=
      ite_eq_right x.property
    simp only [hyes, hno, Finset.sum_const_zero, add_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype lower f, hswap, ← hrest, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x.val.1 = x.val.2 <;> simp [pairMultiplicity, strict, hx]

private theorem abs_pairMultiplicity (f : I × I → ℝ) (x : CanonicalRecordPair I) :
    |pairMultiplicity f x| = pairMultiplicity (fun z ↦ |f z|) x := by
  classical
  simp only [pairMultiplicity]
  split
  · rfl
  · rw [← two_mul, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Ket–bra exchange conjugates each grouped weight. -/
theorem groupedWeight_swap {J P : Type*} [Fintype P] (ψ : J → P → ℂ) (i j : J) :
    groupedWeight ψ j i = conj (groupedWeight ψ i j) := by
  unfold groupedWeight
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

variable {L p D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- A single selection of the crossing labels, in the chosen virtual gauges. -/
abbrev TorusCrossingRecord {Labels : Type*} (block : TorusVertex L L → Labels) :=
  (e : torusCrossingBonds block) → Fin D

/-- The admissible outcomes of a conjugate-paired proposal. -/
abbrev TorusPairedRecord {Labels : Type*} (block : TorusVertex L L → Labels) :=
  CanonicalRecordPair (TorusCrossingRecord (D := D) block)

/-- The unchanged physical norm squared of the native torus tensor state. -/
def torusGaugeNormSq (x : TorusGaugeSample L p D) : ℝ :=
  ∑ σ : TorusVertex L L → Fin p, ‖graphInsertedBondNetwork (fun _ ↦ 1) (torusGaugeTensor x) σ‖ ^ 2

private def realOrderedWeight {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (a : TorusCrossingRecord (D := D) block × TorusCrossingRecord (D := D) block) : ℝ :=
  (groupedWeight (nativeGaugeAmplitude G (torusCrossingBonds block) (torusGaugeTensor x)) a.1 a.2).re

private theorem realOrderedWeight_swap {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (a : TorusCrossingRecord (D := D) block × TorusCrossingRecord (D := D) block) :
    realOrderedWeight x block G a.swap = realOrderedWeight x block G a := by
  simp [realOrderedWeight, groupedWeight_swap (i := a.1) (j := a.2)]

/-- The real diagonal weight or the sum of an off-diagonal weight and its conjugate. -/
def torusPairedWeight {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) : TorusPairedRecord (D := D) block → ℝ :=
  pairMultiplicity (realOrderedWeight x block G)

/-- Each partition and gauge gives the same signed sum. -/
theorem torusPairedWeight_sum {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) :
    ∑ a, torusPairedWeight x block G a = torusGaugeNormSq x := by
  rw [torusPairedWeight, sum_pairMultiplicity _ (realOrderedWeight_swap x block G), Fintype.sum_prod_type]
  exact nativeGaugeRealWeight_sum G (torusCrossingBonds block) (torusGaugeTensor x)

/-- Pairing the conjugates preserves the total absolute real weight. -/
theorem torusPairedWeight_absSum {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) :
    ∑ a, |torusPairedWeight x block G a| = ∑ j : TorusCrossingRecord (D := D) block,
      ∑ k : TorusCrossingRecord (D := D) block, |realOrderedWeight x block G (j,k)| := by
  simp_rw [torusPairedWeight, abs_pairMultiplicity]
  rw [sum_pairMultiplicity _ (fun a ↦ congrArg abs (realOrderedWeight_swap x block G a)), Fintype.sum_prod_type]

/-- The original ordered expression equals the sign of the literal paired proposal. -/
theorem torusRealGroupedSign_eq_paired {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) :
    torusRealGroupedSign x block G = (∑ a, torusPairedWeight x block G a) / (∑ a, |torusPairedWeight x block G a|) := by
  rw [torusPairedWeight_sum, torusPairedWeight_absSum]
  unfold torusRealGroupedSign
  exact congrArg (fun z ↦ z / _) (nativeGaugeRealWeight_sum G (torusCrossingBonds block) (torusGaugeTensor x))

end PEPSProofs.GaugeGrouping

import PEPSProofs.BornTiltSymmetry
import PEPSProofs.ReadoutWickCentered
import PEPSProofs.ReadoutWickEdge

/-! The physical coefficient of a centered Wick term at an ordinary site
or at a site with a fixed sharp outcome. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {p : ℕ}

/-- A sharp outcome keeps one physical row, and an unmeasured site uses
all rows equally. -/
def bornSupportRowWeight (y : Option (Fin p)) (s : Fin p) : ℝ :=
  match y with
  | none => (p : ℝ)⁻¹
  | some a => if s = a then 1 else 0

/-- The number of rows used by the insertion at one site. -/
def bornSupportRowCount (y : Option (Fin p)) : ℕ :=
  y.elim p (fun _ ↦ 1)

theorem bornSupportRowWeight_sum (hp : p ≠ 0) (y : Option (Fin p)) :
    ∑ s, bornSupportRowWeight y s = 1 := by
  have hpc : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  cases y with
  | none =>
    simp only [bornSupportRowWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpc
  | some a => simp [bornSupportRowWeight]

/-- A single entry of the local centered insertion, evaluated on the original
Gaussian sample, including when a sharp row is selected. -/
def bornSupportCenteredPair (y : Option (Fin p)) (i j : I) (x : Sample (Fin p × I)) : ℂ :=
  ∑ s, (bornSupportRowWeight y s : ℂ) * wickCenteredPair (s, i) (s, j) x

private theorem bornSupportCenteredProduct_expand (y : Option (Fin p)) (a b : J → I)
    (x : Sample (Fin p × I)) :
    (∏ j, bornSupportCenteredPair y (a j) (b j) x) =
      ∑ s : J → Fin p, ((∏ j, bornSupportRowWeight y (s j) : ℝ) : ℂ) *
        ∏ j, wickCenteredPair (s j, a j) (s j, b j) x := by
  unfold bornSupportCenteredPair
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem bornSupportCenteredProduct_integrable (y : Option (Fin p)) (a b : J → I) :
    Integrable (fun x ↦ ∏ j, bornSupportCenteredPair y (a j) (b j) x) (law (Fin p × I)) := by
  simp_rw [bornSupportCenteredProduct_expand y a b]
  exact integrable_finsetSum _ fun s _ ↦
    (wickCenteredProduct_integrable (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j))).const_mul _

omit [Fintype I] in
private theorem bornWickDelta_prod (s t : Fin p) (i j : I) :
    wickDelta (s, i) (t, j) = wickDelta s t * wickDelta i j := by
  unfold wickDelta
  by_cases e : t = s <;> by_cases h : j = i <;> simp [Prod.ext_iff, e, h]

omit [Fintype I] [DecidableEq J] in
private theorem bornWickMatchingWeight_split (a b : J → I) (s : J → Fin p) (π : Equiv.Perm J) :
    wickMatchingWeight (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j)) π =
      (if ∀ j, s (π j) = s j then (1 : ℂ) else 0) * wickMatchingWeight a b π := by
  unfold wickMatchingWeight
  simp_rw [bornWickDelta_prod]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [wickDelta, Fintype.prod_ite_zero, Finset.prod_const_one]

private theorem bornSupportPhysicalFactor (hp : p ≠ 0) (y : Option (Fin p))
    (π : Equiv.Perm J) (hπ : π.support = Finset.univ) :
    (∑ s : J → Fin p, if ∀ j, s (π j) = s j then ∏ j, bornSupportRowWeight y (s j) else 0) =
      ((bornSupportRowCount y : ℝ)⁻¹) ^ wickSpinLength π := by
  classical
  cases y with
  | none =>
    have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    have hLength : π.cycleType.card + wickSpinLength π = Fintype.card J := by
      simpa only [hπ, Finset.card_univ, Nat.sub_self, add_zero] using wickSpinLength_add_orbitCount π
    simp only [bornSupportRowWeight, bornSupportRowCount, Option.elim_none, Finset.prod_const, Finset.card_univ]
    have hSplit (s : J → Fin p) :
        (if ∀ j, s (π j) = s j then ((p : ℝ)⁻¹) ^ Fintype.card J else 0) =
          (if ∀ j, s (π j) = s j then (1 : ℝ) else 0) * ((p : ℝ)⁻¹) ^ Fintype.card J := by
      split_ifs <;> simp
    simp_rw [hSplit]
    rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype, wickInvariantFunction_card,
      hπ, Finset.card_univ, Nat.sub_self, add_zero, Nat.cast_pow, ← hLength, pow_add, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hP, one_pow, one_mul]
  | some a =>
    rw [Finset.sum_eq_single (fun _ ↦ a)]
    · simp [bornSupportRowWeight, bornSupportRowCount]
    · intro s _ hs
      have hNot : ¬∀ j, s j = a := fun he ↦ hs (funext he)
      simp only [bornSupportRowWeight, Fintype.prod_ite_zero, Finset.prod_const_one, ite_eq_right hNot, ite_self]
    · simp

/-- The centered product moment uses the prescribed sharp row where present
and the ordinary inverse row count for each Wick spin length elsewhere. -/
theorem bornSupportCenteredProduct_moment (hp : p ≠ 0) (y : Option (Fin p)) (a b : J → I) :
    (∫ x, ∏ j, bornSupportCenteredPair y (a j) (b j) x ∂law (Fin p × I)) =
      ∑ π : Equiv.Perm J, if π.support = Finset.univ then
        ((((bornSupportRowCount y : ℝ)⁻¹) ^ wickSpinLength π : ℝ) : ℂ) *
          wickMatchingWeight a b π else 0 := by
  classical
  simp_rw [bornSupportCenteredProduct_expand y a b]
  rw [integral_finsetSum _ (fun s _ ↦ (wickCenteredProduct_integrable
    (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j))).const_mul _)]
  simp_rw [integral_const_mul, wickCenteredProduct_moment, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π.support = Finset.univ
  · simp only [hπ, ite_true, bornWickMatchingWeight_split, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [← bornSupportPhysicalFactor hp y π hπ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  · simp [hπ]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Sitewise sharp outcomes, with the ordinary insertion at unreported sites. -/
def bornSupportOutcome (H : Finset V) (y : H → Fin p) (v : V) : Option (Fin p) :=
  if hv : v ∈ H then some (y ⟨v, hv⟩) else none

/-- The local Wick insertion is the centered native Gram of the defect
network on the same original graph Gaussian draw. -/
theorem bornSupportCenteredPair_eq_gram (hp : p ≠ 0) (x : gaussianGraphSamples G D p)
    (H : Finset V) (y : H → Fin p) (v : V) (i j : SiteIndex G D v) :
    bornSupportCenteredPair (bornSupportOutcome H y v) (Fintype.equivFin _ i) (Fintype.equivFin _ j) (x v) =
      (activeGram (bornDefectRows (gaussianGraphRows x) H y) v - 1) i j := by
  let o := bornSupportOutcome H y v
  have hCenter :
      bornSupportCenteredPair o (Fintype.equivFin _ i) (Fintype.equivFin _ j) (x v) =
        (∑ s, (bornSupportRowWeight o s : ℂ) * gaussianGraphRows x v s i * conj (gaussianGraphRows x v s j)) -
          (1 : Matrix _ _ ℂ) i j := by
    unfold bornSupportCenteredPair wickCenteredPair gaussianGraphRows
    simp only [mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_assoc]
    have he := congrArg (fun t : ℝ ↦ (t : ℂ)) (bornSupportRowWeight_sum hp o)
    simp only [Complex.ofReal_sum, Complex.ofReal_one] at he
    have hDelta (s : Fin p) : wickDelta (s, Fintype.equivFin _ i) (s, Fintype.equivFin _ j) =
        if i = j then (1 : ℂ) else 0 := by simp [wickDelta, Prod.ext_iff, eq_comm]
    simp_rw [hDelta]
    rw [← Finset.sum_mul, he, one_mul]
  rw [hCenter, Matrix.sub_apply]
  congr 1
  by_cases hv : v ∈ H
  · rw [bornDefectRows_gram hp (gaussianGraphRows x) H y ⟨v, hv⟩ i j]
    simp only [o, bornSupportOutcome, dite_eq_left hv, bornSupportRowWeight,
      apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
    simp
  · simp only [o, bornSupportOutcome, dite_eq_right hv, bornSupportRowWeight,
      Complex.ofReal_inv, Complex.ofReal_natCast, activeGram, Matrix.of_apply,
      bornDefectRows, ← Finset.mul_sum, mul_assoc]

end PEPSProofs.ReadoutBorn

import PEPSProofs.ReadoutWickPermutation

/-! Partial Wick pairings for the rank-one mean of `bias:prop:partialsix`.
The ket and bra sets of noise entries are chosen independently.
At a hole a replica outside U is a deterministic mean entry. -/

open MeasureTheory QICLean.ComplexGaussian PEPSProofs.ReadoutBorn
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

abbrev PartialPairing (J : Type*) := Σ s : Finset J, Σ t : Finset J, (↥s ≃ ↥t)

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Zero I]

def replicaEntry (r : ℂ) (U : Finset J) (j : J) (i : I) (x : Sample I) : ℂ :=
  (if j ∈ U then r else 0) * coordinate i x + (if i = 0 then 1 else 0)

def selected (a : J → I) (U S : Finset J) : Prop :=
  S ⊆ U ∧ ∀ j ∈ Sᶜ, a j = 0

instance (a : J → I) (U S : Finset J) : Decidable (selected a U S) := by
  unfold selected
  infer_instance

def selectedCoeff (r : ℂ) (a : J → I) (U S : Finset J) : ℂ :=
  if selected a U S then r ^ S.card else 0

private theorem replica_sum (r : ℂ) (U : Finset J) (a : J → I) (x : Sample I) :
    (∏ j, replicaEntry r U j (a j) x) =
      ∑ S : Finset J, selectedCoeff r a U S * ∏ j : S, coordinate (a j.val) x := by
  unfold replicaEntry
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_coe_sort S (fun j ↦ coordinate (a j) x)]
  simp only [Finset.prod_ite_zero, Finset.prod_const, one_pow, selectedCoeff, selected,
    Finset.subset_iff]
  split_ifs <;> simp_all

def used (p : PartialPairing J) : Finset J := p.1 ∪ p.2.1

def Fits (p : PartialPairing J) (a b : J → I) : Prop :=
  (∀ j ∈ p.1ᶜ, a j = 0) ∧ (∀ j ∈ p.2.1ᶜ, b j = 0) ∧
    ∀ j : p.1, b (p.2.2 j).val = a j.val

instance (p : PartialPairing J) (a b : J → I) : Decidable (Fits p a b) := by
  unfold Fits
  infer_instance

def partialContribution (t : ℂ) (U : Finset J) (a b : J → I) (p : PartialPairing J) : ℂ :=
  if used p ⊆ U ∧ Fits p a b then t ^ p.1.card else 0

omit [Fintype I] in
private theorem coeff_eq (r : ℂ) (U : Finset J) (a b : J → I) (S T : Finset J) (π : S ≃ T) :
    selectedCoeff r a U S * conj (selectedCoeff r b U T) *
        (if ∀ j : S, b (π j).val = a j.val then (1 : ℂ) else 0) =
      partialContribution (r * conj r) U a b ⟨S,T,π⟩ := by
  have hc : T.card = S.card := by simpa using Fintype.card_congr π.symm
  simp only [partialContribution, selectedCoeff, selected, used, Fits, Finset.union_subset_iff,
    mul_pow, hc]
  split_ifs <;> simp only [map_pow, map_zero, mul_zero, zero_mul, mul_one] <;> grind

def replicaGram (r : ℂ) (U : Finset J) (a b : J → I) (x : Sample I) : ℂ :=
  ∏ j, replicaEntry r U j (a j) x * conj (replicaEntry r U j (b j) x)

private def replicaTerm (r : ℂ) (U : Finset J) (a b : J → I)
    (S T : Finset J) (x : Sample I) : ℂ :=
  selectedCoeff r a U S * conj (selectedCoeff r b U T) *
    ((∏ j : S, coordinate (a j.val) x) * ∏ j : T, conj (coordinate (b j.val) x))

private theorem replicaGram_eq (r : ℂ) (U : Finset J) (a b : J → I) (x : Sample I) :
    replicaGram r U a b x = ∑ S, ∑ T, replicaTerm r U a b S T x := by
  rw [replicaGram, Finset.prod_mul_distrib, ← map_prod, replica_sum, replica_sum, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_mul, map_prod, replicaTerm]
  ac_rfl

private theorem replicaTerm_integrable (r : ℂ) (U : Finset J) (a b : J → I) (S T : Finset J) :
    Integrable (replicaTerm r U a b S T) (law I) := by
  exact (wickCoordinate_matching_integrable (fun j : S ↦ a j.val)
    (fun j : T ↦ b j.val)).const_mul _

theorem replicaGram_integrable (r : ℂ) (U : Finset J) (a b : J → I) :
    Integrable (replicaGram r U a b) (law I) := by
  rw [show replicaGram r U a b = fun x ↦ ∑ S, ∑ T, replicaTerm r U a b S T x from
    funext (replicaGram_eq r U a b)]
  exact integrable_finsetSum _ fun S _ ↦ integrable_finsetSum _ fun T _ ↦
    replicaTerm_integrable r U a b S T

/-- Wick's formula with nonzero mean. Each partial matching is counted once,
including the empty matching. A deterministic copy cannot supply a noise entry. -/
theorem replicaGram_moment (r : ℂ) (U : Finset J) (a b : J → I) :
    (∫ x, replicaGram r U a b x ∂law I) =
      ∑ p : PartialPairing J, partialContribution (r * conj r) U a b p := by
  simp_rw [replicaGram_eq]
  rw [integral_finsetSum _ (fun S _ ↦ integrable_finsetSum _ fun T _ ↦
    replicaTerm_integrable r U a b S T), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_finsetSum _ (fun T _ ↦ replicaTerm_integrable r U a b S T), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  unfold replicaTerm
  rw [integral_const_mul, wickCoordinate_matching_moment (fun j : S ↦ a j.val)
    (fun j : T ↦ b j.val), Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ ↦ coeff_eq r U a b S T π

end PEPSProofs.BiasConstant

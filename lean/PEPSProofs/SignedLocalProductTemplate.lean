import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Endpoint tensors from `app:separatortubes`. The virtual legs are
ordered top, right, bottom, left. The transposition below exchanges
the two nonzero entries, including the physical bit. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Equiv
noncomputable section

abbrev TubeIndex := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Only the internal wire and the physical output carry the bit s. -/
def wireIndex (left : Bool) (s : Fin 2) : TubeIndex :=
  if left then (s, 0, s, 0, 0) else (s, 0, 0, 0, s)

/-- Choosing a sign exchanges the weights of the two possible bits. -/
def template (left sign : Bool) (i : TubeIndex) : ℂ :=
  if i = wireIndex left 0 then (if sign then 1 / 2 else 1)
  else if i = wireIndex left 1 then (if sign then 1 else 1 / 2)
  else 0

def flipIndex (left : Bool) : Perm TubeIndex :=
  Equiv.swap (wireIndex left 0) (wireIndex left 1)

theorem template_flip (left sign : Bool) (i : TubeIndex) :
    template left (!sign) (flipIndex left i) = template left sign i := by
  have h : wireIndex left 0 ≠ wireIndex left 1 := by
    cases left <;> decide
  by_cases h0 : i = wireIndex left 0
  · subst i
    cases sign <;> simp [flipIndex, template, h.symm]
  by_cases h1 : i = wireIndex left 1
  · subst i
    cases sign <;> simp [flipIndex, template, h.symm]
  rw [flipIndex, Equiv.swap_apply_of_ne_of_ne h0 h1]
  simp [template, h0, h1]

/-- Squared norm of the two physical outputs after the wire has copied
the common internal bit to its two endpoints. -/
theorem template_pair_norm (a b : Bool) :
    (∑ s : Fin 2, ‖template true a (wireIndex true s) *
      template false b (wireIndex false s)‖ ^ 2) = if a = b then (17 / 16 : ℝ) else 1 / 2 := by
  cases a <;> cases b <;> norm_num [Fin.sum_univ_two, template, wireIndex, norm_mul]

/-- We test the squared Frobenius distance on all 32 complex entries. -/
def endpointError (left sign : Bool) (x : TubeIndex → ℂ) : ℝ :=
  ∑ i, ‖x i - template left sign i‖ ^ 2

theorem endpointError_flip (left sign : Bool) (x : TubeIndex → ℂ) :
    endpointError left (!sign) (fun i ↦ x ((flipIndex left).symm i)) =
      endpointError left sign x := by
  symm
  refine Fintype.sum_equiv (flipIndex left) _ _ fun i ↦ ?_
  simp only [Equiv.symm_apply_apply, template_flip]

/-- At radius below one quarter a sample determines at most one sign.
A single entry already separates the two template balls. -/
theorem endpoint_label_unique {left a b : Bool} {x : TubeIndex → ℂ} {ρ : ℝ}
    (hρ : ρ < 1 / 16) (ha : endpointError left a x ≤ ρ)
    (hb : endpointError left b x ≤ ρ) : a = b := by
  let i := wireIndex left 0
  have near (s : Bool) (hs : endpointError left s x ≤ ρ) : ‖x i - template left s i‖ < 1 / 4 := by
    have h : ‖x i - template left s i‖ ^ 2 < 1 / 16 :=
      ((single_le_sum (f := fun j ↦ ‖x j - template left s j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans hs).trans_lt hρ
    nlinarith
  by_contra hne
  have hdist : ‖template left a i - template left b i‖ = 1 / 2 := by
    have hdiff : template left false i - template left true i = 1 / 2 := by
      simp only [i, template, ↓reduceIte, Bool.false_eq_true]
      ring
    cases a <;> cases b <;> try contradiction
    · rw [hdiff]; norm_num
    · rw [norm_sub_rev, hdiff]; norm_num
  have h := norm_sub_le_norm_sub_add_norm_sub (template left a i) (x i) (template left b i)
  rw [hdist, norm_sub_rev (template left a i)] at h
  linarith only [h, near a ha, near b hb]

end

end PEPSProofs.SignedLocalProduct

import PEPSProofs.BiasConstantLogTail
import PEPSProofs.BiasConstantSupportCost

/-! From component moments to a two-sided logarithmic bound in
`bias:prop:partialsix`. Each support is indexed by its ordinary sites,
so the two holes contribute two more vertices. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V] {ν : Measure Ω}

/-- The integrated form of the deletion bound at q = 3/2. -/
def DeletionMoment (ν : Measure Ω) (F : Ω → Finset V → ℝ) : Prop :=
  ∀ W A : Finset V, W ⊆ A →
    Integrable (fun x ↦ (F x W / F x A) ^ (3 / 2 : ℝ)) ν ∧
      (∫ x, (F x W / F x A) ^ (3 / 2 : ℝ) ∂ν) ≤ (1.368 : ℝ) ^ (A \ W).card

/-- Cost for a marked component with n ordinary sites and two holes. -/
def componentCost (n : ℕ) (a : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(6 / 11) : ℝ) * a ^ (6 / 11 : ℝ) *
    (1.368 : ℝ) ^ ((8 / 11 : ℝ) * ↑(n + 1))

private theorem deletion_count {U A B S : Finset V} (ha : U ⊆ A) (hb : U ⊆ B)
    (hs : S ⊆ U) (hcard : A.card + B.card = 2 * U.card + 2) :
    (A \ (U \ S)).card + (B \ (U \ S)).card = 2 * (S.card + 2 - 1) := by
  have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans ha :
    U \ S ⊆ A)
  have h₂ := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans hb :
    U \ S ⊆ B)
  have h₃ := Finset.card_sdiff_add_card_eq_card hs
  omega

variable {F : Ω → Finset V → ℝ} {U A B : Finset V}

/-- The two denominators need not have the same number of active sites.
Only their combined deletion count enters the bound. -/
theorem fractional_direction (hpos : ∀ᵐ x ∂ν, ∀ S, 0 < F x S)
    (hdel : DeletionMoment ν F) (ha : U ⊆ A) (hb : U ⊆ B)
    (hcard : A.card + B.card = 2 * U.card + 2)
    (S : Finset (Finset V)) (hs : ∀ C ∈ S, C ⊆ U)
    (T : Finset V → Ω → ℝ) (a : Finset V → ℝ)
    (hmom : ∀ C ∈ S, 0 ≤ a C ∧ Integrable (fun x ↦ |T C x| ^ 2) ν ∧
      (∫ x, |T C x| ^ 2 ∂ν) ≤ a C ^ 2)
    {Q : Ω → ℝ} (hq : AEMeasurable Q ν)
    (hexp : ∀ᵐ x ∂ν, |Q x - 1| = |(∑ C ∈ S, T C x / 2 * F x (U \ C) ^ 2) /
      (F x A * F x B)|) :
    Integrable (fun x ↦ |Q x - 1| ^ (6 / 11 : ℝ)) ν ∧
      (∫ x, |Q x - 1| ^ (6 / 11 : ℝ) ∂ν) ≤ ∑ C ∈ S, componentCost C.card (a C) := by
  let R (D C : Finset V) (x : Ω) := F x (U \ C) / F x D
  refine support_sum S hq (fun C x ↦ T C x / 2 * R A C x * R B C x) _ ?_ ?_
  · filter_upwards [hexp] with x hx
    rw [hx, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun C _ ↦ congrArg abs ?_
    unfold R
    ring
  · intro C hc
    obtain ⟨hn, hi, hT⟩ := hmom C hc
    have hR (D : Finset V) : ∀ᵐ x ∂ν, 0 ≤ R D C x :=
      hpos.mono fun _ h ↦ (div_pos (h _) (h _)).le
    obtain ⟨hi₁, h₁⟩ := hdel (U \ C) A (Finset.sdiff_subset.trans ha)
    obtain ⟨hi₂, h₂⟩ := hdel (U \ C) B (Finset.sdiff_subset.trans hb)
    have bound := support_cost (T := T C) (R₁ := R A C) (R₂ := R B C) (μ := ν)
      (n := C.card + 2) hn (deletion_count ha hb (hs C hc) hcard) (hR A) (hR B)
      hi hi₁ hi₂ hT h₁ h₂
    exact bound

variable {L : ℕ}

/-- The forward and inverse cross-ratios have equal cost. The forward
deletion paths both add one hole and the inverse paths add two and zero. -/
theorem two_hole_log
    (f : Ω → Finset (TorusVertex L L) → ℝ)
    (hpos : ∀ᵐ x ∂ν, ∀ D, 0 < f x D) (hmeas : ∀ D, Measurable fun x ↦ f x D)
    (hdel : DeletionMoment ν f)
    (W : Finset (TorusVertex L L)) (v w : TorusVertex L L)
    (hvw : v ≠ w) (hv : v ∉ W) (hw : w ∉ W)
    (S : Finset (Finset (TorusVertex L L))) (hs : ∀ C ∈ S, C ⊆ W)
    (T : Finset (TorusVertex L L) → Ω → ℝ) (a : Finset (TorusVertex L L) → ℝ)
    (hmom : ∀ C ∈ S, 0 ≤ a C ∧ Integrable (fun x ↦ |T C x| ^ 2) ν ∧
      (∫ x, |T C x| ^ 2 ∂ν) ≤ a C ^ 2)
    (hexp : ∀ x, f x (insert v (insert w W)) * f x W - f x (insert v W) * f x (insert w W) =
      ∑ C ∈ S, T C x / 2 * f x (W \ C) ^ 2) :
    let Q := fun x ↦ crossRatio (f x) W v w
    Integrable (fun x ↦ Real.log (Q x)) ν ∧
    (∫ x, |Real.log (Q x)| ∂ν) ≤
      2 * (∑ C ∈ S, componentCost C.card (a C)) / (6 / 11 : ℝ) := by
  intro Q
  have hQ : Measurable Q :=
    ((hmeas _).mul (hmeas _)).div ((hmeas _).mul (hmeas _))
  have hp : ∀ᵐ x ∂ν, 0 < Q x := hpos.mono fun _ hx ↦
    div_pos (mul_pos (hx _) (hx _)) (mul_pos (hx _) (hx _))
  have hvi : v ∉ insert w W := by simp [hvw, hv]
  rw [two_mul]
  refine log_bound_of_fractional (by norm_num) (by norm_num) hQ.aemeasurable hp ?_ ?_
  · refine fractional_direction hpos hdel (Finset.subset_insert v W) (Finset.subset_insert w W)
      (by rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hw]; omega)
      S hs T a hmom hQ.aemeasurable ?_
    filter_upwards [hpos] with x hx
    dsimp only [Q, crossRatio]
    rw [← hexp, div_sub_one (mul_pos (hx _) (hx _)).ne']
  · refine fractional_direction (Q := fun x ↦ (Q x)⁻¹) hpos hdel
      ((Finset.subset_insert w W).trans (Finset.subset_insert v _)) Finset.Subset.rfl
      (by rw [Finset.card_insert_of_notMem hvi, Finset.card_insert_of_notMem hw]; omega)
      S hs T a hmom hQ.inv.aemeasurable ?_
    filter_upwards [hpos] with x hx
    dsimp only [Q, crossRatio]
    rw [← hexp, inv_div, div_sub_one (mul_pos (hx _) (hx _)).ne', abs_div, abs_div,
      abs_sub_comm]

end PEPSProofs.BiasConstant

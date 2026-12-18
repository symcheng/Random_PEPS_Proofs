import PEPSProofs.LowCornerStep
import PEPSProofs.UniformFrontierActual

/-! Use the common-inactive and detached estimates for the Gaussian cut.
After all common inactive sites have been removed, the only remaining
local comparison is the one for active neighbors. -/

namespace PEPSProofs.LowCorner

open MeasureTheory
open FrontierFive (Cut)
open UniformFrontier (haar)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} {c : Cut G} {x w : V} {U : Finset V}

/-- The mixed local inequality for a specified active input neighborhood. -/
def ActiveContact (D p : ℕ) (U : Finset V) (w : V) (c : Cut G) (x : V) : Prop :=
  let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U (insert w U)
  let o := (c.profile x).1
  let t := (c.profile x).2
  let k := (p : ℝ) * (D : ℝ) ^ (o + t)
  let f := (haar D p o t : ℝ)
  let A := f * (1 - 1 / k ^ 2)
  let B := f * (1 + 2 / k) / k
  let h := ∏ y ∈ c.spectatorSites x, (haar D p (c.profile y).1 (c.profile y).2 : ℝ)
  let V' := branch D p c x true E
  let U' := branch D p c x false E
  E c ≤ A * V' + B * h * U' + 7 * A / (3 * k) * Real.sqrt (V' * h * U')

def Saturated (U : Finset V) (w : V) (c : Cut G) : Prop :=
  (insert w U)ᶜ ⊆ c.removed

instance (U : Finset V) (w : V) (c : Cut G) : Decidable (Saturated U w c) := by
  unfold Saturated
  infer_instance

noncomputable def activeError (D p : ℕ) (U : Finset V) (w : V) (c : Cut G) : ℝ :=
  if Saturated U w c then c.gaussianErrorMean (D := D) (p := p) U (insert w U) else 0

theorem Saturated.child (hs : Saturated U w c) (x : V) (J : Finset V) (keep : Bool) :
    Saturated U w (c.child x J keep) := by
  exact fun _ hv ↦ Finset.mem_insert_of_mem (hs hv)

omit [DecidableRel G.Adj] in
theorem Saturated.active (hs : Saturated U w c) (hx : x ∉ c.removed) (h : x ≠ w) : x ∈ U := by
  by_contra hu
  exact hx (hs (Finset.mem_compl.mpr (by simp [h, hu])))

theorem Saturated.selected_subset (hs : Saturated U w c) (hf : c.Far w 2) :
    c.selected.image Prod.fst ⊆ U := by
  intro v hv
  have h := mem_sites.mp hv
  apply hs.active (c.root_not_removed v h)
  intro he
  have hl := Cut.root_far hf h
  simp [he] at hl

theorem Saturated.fresh_subset (hs : Saturated U w c) (hf : c.Far w 2)
    (hx : 0 < (c.profile x).1) : c.freshNeighbors x ⊆ U := by
  intro v hv
  apply hs.active (Finset.mem_sdiff.mp hv).2
  rintro rfl
  have hl := Cut.root_far hf hx
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr (fresh_adj hv).symm] at hl
  omega

theorem activeError_nonneg (D p : ℕ) (U : Finset V) (w : V) (c : Cut G) :
    0 ≤ activeError D p U w c := by
  unfold activeError
  split
  · exact integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact le_rfl

theorem active_branch_eq (D p : ℕ) (hs : Saturated U w c) (x : V) (keep : Bool) :
    branch D p c x keep (activeError D p U w) =
      branch D p c x keep (fun d ↦ d.gaussianErrorMean (D := D) (p := p) U (insert w U)) := by
  unfold branch
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [activeError, ite_eq_left (hs.child x J keep)]

theorem active_branch_nonneg (grid : Grid G) (dims : Pair D p)
    (hx : 0 < (c.profile x).1) (U : Finset V) (w : V) (keep : Bool) :
    0 ≤ branch D p c x keep (activeError D p U w) := by
  rw [branch, ← cutDegree_eq, ← cutCount_grade (cutDegree_pos (mem_sites.mpr hx))]
  exact Finset.sum_nonneg fun _ hJ ↦ mul_nonneg (fresh_mass_nonneg grid dims c x hJ)
    (activeError_nonneg D p U w _)

theorem active_bounds (grid : Grid G) (dims : Pair D p)
    (contact : ∀ (c : Cut G) (x : V), c.Far w 2 → 0 < (c.profile x).1 →
      (c.freshNeighbors x).Nonempty → c.selected.image Prod.fst ⊆ U →
      c.freshNeighbors x ⊆ U → ActiveContact D p U w c x) :
    LocalBounds D p w (activeError D p U w : Cut G → ℝ) := by
  obtain ⟨hD, _, hp, _⟩ := dims.bounds
  let _ : NeZero D := ⟨by omega⟩
  have hi (c : Cut G) : activeError D p U w c ≤
      c.gaussianErrorMean (D := D) (p := p) U (insert w U) := by
    unfold activeError
    split
    · exact le_rfl
    · exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨activeError_nonneg D p U w, ?_, ?_, ?_, ?_⟩
  · intro c
    have hh := c.gaussianErrorMean_initial (D := D) p hp U (insert w U)
    rw [c.cutHaarListAt_factor_eq] at hh
    exact (hi c).trans hh
  · intro c h
    exact (hi c).trans (c.gaussianErrorMean_empty hp U _ h).le
  · intro c x hf hx hne
    dsimp only
    by_cases hs : Saturated U w c
    · rw [activeError, ite_eq_left hs, active_branch_eq D p hs, active_branch_eq D p hs]
      exact contact c x hf hx hne (hs.selected_subset hf) (hs.fresh_subset hf hx)
    · have hV := active_branch_nonneg grid dims hx U w true
      have hU := active_branch_nonneg grid dims hx U w false
      have hh : 0 ≤ ∏ y ∈ c.spectatorSites x, (haar D p (c.profile y).1 (c.profile y).2 : ℝ) :=
        Finset.prod_nonneg fun _ hy ↦ Rat.cast_nonneg.mpr
          (local_bounds grid dims (mem_spectator.mp hy).2).1.le
      have hA := Rat.cast_nonneg (K := ℝ) |>.mpr (coeff_nonneg dims (grade_le grid c x)).1
      rw [matrixCoeff, rows, cutCount_grade (cutDegree_pos (mem_sites.mpr hx)), cutDegree_eq] at hA
      push_cast at hA
      have h₀ : 0 ≤ (haar D p (c.profile x).1 (c.profile x).2 : ℝ) :=
        Rat.cast_nonneg.mpr (local_bounds grid dims (mem_sites.mpr hx)).1.le
      rw [activeError, ite_eq_right hs]
      positivity
  · intro c x hf hx he
    by_cases hs : Saturated U w c
    · have hu := hs.selected_subset hf (mem_sites.mpr hx)
      rw [activeError, ite_eq_left hs, activeError, ite_eq_left (hs.child x ∅ true)]
      exact c.gaussianErrorMean_active_detached_at hD hp x hx he U _ hu (Finset.mem_insert_of_mem hu)
    · rw [activeError, ite_eq_right hs]
      exact mul_nonneg (Rat.cast_nonneg.mpr (local_bounds grid dims (mem_sites.mpr hx)).1.le)
        (activeError_nonneg D p U w _)

end PEPSProofs.LowCorner

import PEPSProofs.FrontierContactUniform
import PEPSProofs.FrontierDetachedHaar
import PEPSProofs.FrontierUniformInitial
import PEPSProofs.FrontierUniformTrace

/-! The four reference certificates applied to the original Gaussian cut states. -/

open MeasureTheory
open scoped BigOperators

namespace PEPSProofs.UniformFrontier

open FrontierFive (Cut FixedExteriorDecay)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

private theorem weighted_child_sum_le_reference (b : Reference) (c : Cut G) (x : V)
    (S : Finset (Finset V)) (hS : S ⊆ (c.freshNeighbors x).powerset)
    (keep : Bool) (E : Cut G → ℝ) (hE : ∀ c, 0 ≤ E c) :
    (∑ J ∈ S, (1 / (b.bond : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J keep)) ≤
      b.childErrorSum c x keep E := by
  unfold Reference.childErrorSum
  calc
    _ ≤ ∑ J ∈ (c.freshNeighbors x).powerset,
        (1 / (b.bond : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J keep) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun J _ _ ↦ mul_nonneg (by positivity) (hE _))
    _ = _ := Finset.sum_congr rfl (fun J hJ ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)])

private theorem ref_contact (b : Reference) (hp : b.physical ≤ p) (hdegree : ∀ v, G.degree v = 4)
    (c : Cut G) (x : V) (hsel : 0 < (c.profile x).1) (U U' : Finset V) (hxU : x ∈ U) (hxU' : x ∈ U') :
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := b.bond) (p := p) U U'
    let o := (c.profile x).1
    let t := (c.profile x).2
    let H := ∏ v ∈ c.spectatorSites x, (haar b.bond b.physical (c.profile v).1 0 : ℝ)
    E c ≤ (Real.sqrt ((matrixCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x true E) +
      Real.sqrt ((scalarCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x false E * H)) ^ 2 := by
  intro E o t H
  let _ : NeZero b.bond := ⟨by cases b <;> decide⟩
  have hd : 2 ≤ b.bond := by cases b <;> decide
  have hp₂ : 2 ≤ b.physical := by cases b <;> decide
  have hpp : 1 < p := by omega
  have hr := c.rootType_mem x (hdegree x) hsel
  have ⟨hm₀, hs₀, _⟩ := b.charge_nonneg (c.profile x) hr
  have ⟨_, hm, hs⟩ := charges_decrease hd hp₂ hp hsel (le_refl t)
  have hE (d : Cut G) : 0 ≤ E d := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let P := fun (J : Finset V) (keep : Bool) ↦
    (1 / (b.bond : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J keep)
  have hP (J : Finset V) (keep : Bool) : 0 ≤ P J keep := mul_nonneg (by positivity) (hE _)
  have hScalar : c.scalarChoices x ⊆ (c.freshNeighbors x).powerset := Finset.erase_subset _ _
  have hMatrix : c.matrixChoices x ⊆ (c.freshNeighbors x).powerset := by
    unfold Cut.matrixChoices
    split
    · exact hScalar
    · exact Finset.Subset.rfl
  have hM : (matrixCharge b.bond p o t : ℝ) * (∑ J ∈ c.matrixChoices x, P J true) ≤
      (matrixCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x true E :=
    mul_le_mul (by exact_mod_cast hm) (weighted_child_sum_le_reference b c x _ hMatrix true E hE)
      (Finset.sum_nonneg fun J _ ↦ hP J true) (Rat.cast_nonneg.mpr hm₀)
  let Hp := ∏ v ∈ c.spectatorSites x, (haar b.bond p (c.profile v).1 (c.profile v).2 : ℝ)
  have hHp₀ : 0 ≤ Hp := Finset.prod_nonneg fun v hv ↦ Rat.cast_nonneg.mpr
    (haar_nonneg hd (hp₂.trans hp) (Finset.mem_filter.mp hv).2 _)
  have hH : Hp ≤ H := by
    refine Finset.prod_le_prod₀ (fun v hv ↦ Rat.cast_nonneg.mpr
      (haar_nonneg hd (hp₂.trans hp) (Finset.mem_filter.mp hv).2 _)) fun v hv ↦ ?_
    exact_mod_cast (charges_decrease hd hp₂ hp (Finset.mem_filter.mp hv).2 (Nat.zero_le _)).1
  have hS : (scalarCharge b.bond p o t : ℝ) * Hp * (∑ J ∈ c.scalarChoices x, P J false) ≤
      (scalarCharge b.bond b.physical o t : ℝ) * b.childErrorSum c x false E * H := calc
    _ ≤ ((scalarCharge b.bond b.physical o t : ℝ) * H) * b.childErrorSum c x false E :=
      mul_le_mul (mul_le_mul (by exact_mod_cast hs) hH hHp₀ (Rat.cast_nonneg.mpr hs₀))
        (weighted_child_sum_le_reference b c x _ hScalar false E hE)
        (Finset.sum_nonneg fun J _ ↦ hP J false)
        (mul_nonneg (Rat.cast_nonneg.mpr hs₀) (hHp₀.trans hH))
    _ = _ := by ring
  exact (c.gaussianErrorMean_common_active_contact_at hd x hpp hsel U U' hxU hxU').trans
    (Cut.sqrt_add_sq_monotone hM hS)

/-- The reference recurrence applies to the original Gaussian sample. -/
theorem Reference.actualLocalBounds (b : Reference) (hp : b.physical ≤ p) (hdegree : ∀ v, G.degree v = 4)
    (U : Finset V) (w : V) :
    LocalBounds b w (fun c : Cut G ↦ c.gaussianErrorMean (D := b.bond) (p := p) U (insert w U)) := by
  let _ : NeZero b.bond := ⟨by cases b <;> decide⟩
  have hd : 2 ≤ b.bond := by cases b <;> decide
  have hp₂ : 2 ≤ b.physical := by cases b <;> decide
  have hpp : 1 < p := by omega
  refine ⟨fun c ↦ c.gaussianErrorMean_initial_reference b hp hdegree U _,
    fun c h ↦ (c.gaussianErrorMean_empty hpp U _ h).le, ?_, ?_⟩
  · intro c x hne hsel _ _
    by_cases hxU : x ∈ U
    · exact ref_contact b hp hdegree c x hsel U _ hxU (Finset.mem_insert_of_mem hxU)
    · have hNo : x ∉ insert w U := by simp [Finset.mem_insert, hne, hxU]
      change c.gaussianErrorMean (D := b.bond) (p := p) U (insert w U) ≤ _
      rw [c.gaussianErrorMean_of_common_inactive hpp x U _ hsel hxU hNo]
      positivity
  · intro c x hne hsel hzero
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := b.bond) (p := p) U (insert w U)
    have hE₀ : 0 ≤ E (c.child x ∅ true) := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change E c ≤ _ * E (c.child x ∅ true)
    by_cases hxU : x ∈ U
    · refine (c.gaussianErrorMean_active_detached_at hd hpp x hsel hzero U _ hxU
        (Finset.mem_insert_of_mem hxU)).trans (mul_le_mul_of_nonneg_right ?_ hE₀)
      exact_mod_cast (charges_decrease hd hp₂ hp hsel (le_refl (c.profile x).2)).1
    · have hNo : x ∉ insert w U := by simp [Finset.mem_insert, hne, hxU]
      rw [show E c = 0 from c.gaussianErrorMean_of_common_inactive hpp x U _ hsel hxU hNo]
      exact mul_nonneg (Rat.cast_nonneg.mpr (haar_nonneg hd hp₂ hsel _)) hE₀

theorem Reference.actualFixedExteriorDecay (b : Reference) (hp : b.physical ≤ p)
    (hdegree : ∀ v, G.degree v = 4) (m : ℕ) :
    FixedExteriorDecay G b.bond p m ((b.bond + 1 : ℝ) ^ (2 * m) * Real.sqrt 40)
      (-Real.log (b.rate : ℝ) / 2) := by
  let _ : NeZero b.bond := ⟨by cases b <;> decide⟩
  have hp₂ : 2 ≤ b.physical := by cases b <;> decide
  have hRate : 0 < (b.rate : ℝ) := by exact_mod_cast b.rate_range.1
  apply FrontierFive.fixedExteriorDecay_of_gaussianSectorDecay (by omega) hdegree m (by norm_num) hRate
  intro U w t c _ hfar
  have h := projected_frontier_decay b hdegree w _ (b.actualLocalBounds hp hdegree U w) t c hfar
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hRate.le _))
  have hw : b.weight c.selected.card ≤ 1 := by
    by_cases hzero : c.selected.card = 0
    · rw [hzero, b.weight_zero]; norm_num
    · exact (b.weight_bounds (by omega)).2.1
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (by exact_mod_cast hw : (b.weight c.selected.card : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 40)

end PEPSProofs.UniformFrontier

import PEPSProofs.AmplitudeFinitePowersFactor
import PEPSProofs.AmplitudeFinitePowersMask

/-! Restricting variables to a subregion gives precisely its induced hard-core polynomial. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A U Λ : Finset V}

def inside (U : Finset V) : Set (Finset V) := {A | A ⊆ U}

theorem keep_familyVariables [Fintype V] (G : SimpleGraph V) (ha : A ⊆ U) :
    keep (inside U) (familyVariables G A) = familyVariables G A := by
  rw [familyVariables_patches, map_prod]
  exact Finset.prod_congr rfl fun S hs ↦ keep_X ((mem_patches.mp hs).1.trans ha)

theorem keep_familyVariables_zero [Fintype V] (G : SimpleGraph V) (ha : ¬ A ⊆ U) :
    keep (inside U) (familyVariables G A) = 0 := by
  obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp ha
  let C := (G.induce (A : Set V)).connectedComponentMk ⟨x, hx⟩
  have hp : componentPatch G A C ∈ patches G A := mem_patches.mpr
    ⟨componentPatch_subset C, componentPatch_connected C, componentPatch_closed C⟩
  rw [familyVariables_patches, map_prod]
  exact Finset.prod_eq_zero hp (keep_X_zero fun h ↦
    hn (h (mem_componentPatch.mpr ⟨hx, rfl⟩)))

variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {w : Finset V → ℕ}

abbrev hardSeries (G : SimpleGraph V) [DecidableRel G.Adj] (Λ : Finset V)
    (w : Finset V → ℕ) : PatchSeries (Finset V) := hardCore G Λ w

theorem hardSeries_constant (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A) :
    constantCoeff (hardSeries G Λ w) = 1 := by
  exact hardCore_constant G Λ w hw

theorem hardSeries_restrict (G : SimpleGraph V) [DecidableRel G.Adj] (w : Finset V → ℕ)
    (hs : U ⊆ Λ) :
    PowerSeries.map (keep (inside U)) (hardSeries G Λ w) = hardSeries G U w := by
  unfold hardSeries
  rw [← Polynomial.polynomial_map_coe]
  congr 1
  unfold hardCore
  rw [Polynomial.map_sum]
  have hsub : (U.powerset.filter fun A ↦ ∀ v ∈ A, ∃ u ∈ A, G.Adj v u) ⊆
      (Λ.powerset.filter fun A ↦ ∀ v ∈ A, ∃ u ∈ A, G.Adj v u) :=
    Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hs)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun A ha ↦ ?_
    rw [Polynomial.map_monomial,
      keep_familyVariables G (Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
  · intro A ha hn
    have h : ¬ A ⊆ U := fun h ↦ hn (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp ha).2⟩)
    rw [Polynomial.map_monomial, keep_familyVariables_zero G h, map_zero]

variable {d : Finset V →₀ ℕ} {n : ℕ}

/-- The sites used by the monomial, ignoring repeated occurrences. -/
def sites (d : Finset V →₀ ℕ) : Finset V := d.support.biUnion id

omit [Fintype V] in
theorem sites_subset : sites d ⊆ U ↔ ↑d.support ⊆ inside U := by
  exact Finset.biUnion_subset_iff_forall_subset

theorem hard_log_coeff_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A) (hs : U ⊆ Λ) (hd : sites d ⊆ U) :
    (coeff n (logOf (hardSeries G Λ w))).coeff d =
      (coeff n (logOf (hardSeries G U w))).coeff d := by
  rw [← log_coeff_keep (hardSeries_constant G hw) (sites_subset.mp hd),
    hardSeries_restrict G w hs]

theorem hard_log_sites_subset (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A)
    (hd : d ∈ (coeff n (logOf (hardSeries G Λ w))).support) : sites d ⊆ Λ := by
  exact sites_subset.mpr (log_support_of_keep (hardSeries_constant G hw)
    (hardSeries_restrict G w (Finset.Subset.refl Λ)) hd)

theorem hard_log_restrict (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A)
    (hd : d ∈ (coeff n (logOf (hardSeries G Λ w))).support) :
    d ∈ (coeff n (logOf (hardSeries G (sites d) w))).support := by
  rw [MvPolynomial.mem_support_iff,
    ← hard_log_coeff_local G hw (hard_log_sites_subset hw hd) (Finset.Subset.refl _)]
  exact MvPolynomial.mem_support_iff.mp hd

theorem hard_log_empty (G : SimpleGraph V) [DecidableRel G.Adj] (w : Finset V → ℕ) :
    logOf (hardSeries G ∅ w) = 0 := by
  have he : hardSeries G ∅ w = 1 := by
    simp [hardSeries, hardCore, Finset.filter_singleton, familyWeight, familyVariables]
  rw [he, logOf_eq, sub_self]
  simp

theorem hard_log_connected (hw : ∀ A ⊆ Λ, A.Nonempty → 0 < w A)
    (hd : d ∈ (coeff n (logOf (hardSeries G Λ w))).support) :
    (G.induce (sites d : Set V)).Connected := by
  have hs := hard_log_sites_subset hw hd
  have ht := hard_log_restrict hw hd
  apply connected_of_no_split
  · by_contra! he
    rw [he, hard_log_empty, map_zero] at ht
    simp at ht
  intro A B he hdis hno
  rw [he] at hs ht ⊢
  have hA := hardSeries_constant G (w := w) (Λ := A)
    fun T hT ↦ hw T (hT.trans (Finset.subset_union_left.trans hs))
  have hB := hardSeries_constant G (w := w) (Λ := B)
    fun T hT ↦ hw T (hT.trans (Finset.subset_union_right.trans hs))
  have hp : hardSeries G (A ∪ B) w = hardSeries G A w * hardSeries G B w := by
    rw [hardSeries, hardCore_union w hdis hno, Polynomial.coe_mul]
  rw [hp] at ht
  rw [← he, sites_subset, sites_subset]
  exact log_support_product hA hB (hardSeries_restrict G w (Finset.Subset.refl A))
    (hardSeries_restrict G w (Finset.Subset.refl B)) ht

end PEPSProofs.AmplitudeFinitePowers

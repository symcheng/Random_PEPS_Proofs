import Mathlib.Algebra.MvPolynomial.Rename
import PEPSProofs.AmplitudeFinitePowersFormal

/-! Deleting patch variables preserves exactly the coefficients supported on the retained list. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

variable {ι : Type*}

/-- Set all patch variables outside the allowed list to zero. -/
def keep (S : Set ι) : MvPolynomial ι ℚ →+* MvPolynomial ι ℚ :=
  ((MvPolynomial.rename (Subtype.val : S → ι)).comp
    (MvPolynomial.killCompl Subtype.val_injective)).toRingHom

theorem keep_X {S : Set ι} {i : ι} (hi : i ∈ S) :
    keep S (MvPolynomial.X i) = MvPolynomial.X i := by
  have e := MvPolynomial.rename_X (R := ℚ) (Subtype.val : S → ι) ⟨i, hi⟩
  change MvPolynomial.rename (Subtype.val : S → ι)
    (MvPolynomial.killCompl Subtype.val_injective (MvPolynomial.X i)) = _
  rw [← show _ = MvPolynomial.X i from e, MvPolynomial.killCompl_rename_app]

theorem keep_X_zero {S : Set ι} {i : ι} (hi : i ∉ S) :
    keep S (MvPolynomial.X i) = 0 := by
  have h : i ∉ Set.range (Subtype.val : S → ι) := by
    rintro ⟨j, rfl⟩
    exact hi j.property
  change MvPolynomial.rename (Subtype.val : S → ι)
    (MvPolynomial.killCompl Subtype.val_injective (MvPolynomial.X i)) = 0
  rw [MvPolynomial.killCompl, MvPolynomial.aeval_X, dite_eq_right h, map_zero]

theorem coeff_keep {S : Set ι} (p : MvPolynomial ι ℚ) {d : ι →₀ ℕ}
    (hd : ↑d.support ⊆ S) : (keep S p).coeff d = p.coeff d := by
  let f : S → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hs : ↑d.support ⊆ Set.range f := fun i hi ↦ ⟨⟨i, hd hi⟩, rfl⟩
  change (MvPolynomial.rename f (MvPolynomial.killCompl hf p)).coeff d = _
  rw [← d.mapDomain_comapDomain f hf hs, MvPolynomial.coeff_rename_mapDomain f hf,
    MvPolynomial.coeff_killCompl]

theorem coeff_keep_zero {S : Set ι} (p : MvPolynomial ι ℚ) {d : ι →₀ ℕ}
    (hd : ¬ ↑d.support ⊆ S) : (keep S p).coeff d = 0 := by
  classical
  change (MvPolynomial.rename (Subtype.val : S → ι)
    (MvPolynomial.killCompl Subtype.val_injective p)).coeff d = 0
  apply MvPolynomial.coeff_rename_eq_zero
  rintro u rfl
  exfalso
  apply hd
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
  exact j.property

variable {Z : (MvPolynomial ι ℚ)⟦X⟧} {d : ι →₀ ℕ} {n : ℕ}

/-- The mixed coefficient can be read using only the listed variables. -/
theorem log_coeff_keep (hZ : constantCoeff Z = 1) {S : Set ι} (hd : ↑d.support ⊆ S) :
    (coeff n (logOf (PowerSeries.map (keep S) Z))).coeff d = (coeff n (logOf Z)).coeff d := by
  rw [← map_logOf _ hZ, coeff_map, coeff_keep _ hd]

theorem log_support_of_keep (hZ : constantCoeff Z = 1)
    {S : Set ι} (hs : PowerSeries.map (keep S) Z = Z)
    (hd : d ∈ (coeff n (logOf Z)).support) : ↑d.support ⊆ S := by
  by_contra hn
  apply MvPolynomial.mem_support_iff.mp hd
  have e := coeff_keep_zero (coeff n (logOf Z)) hn
  rwa [← coeff_map, map_logOf _ hZ, hs] at e

/-- If the restricted partition splits, each log monomial lies on one side. -/
theorem log_support_product {W : (MvPolynomial ι ℚ)⟦X⟧}
    (hZ : constantCoeff Z = 1) (hW : constantCoeff W = 1)
    {S T : Set ι} (hS : PowerSeries.map (keep S) Z = Z)
    (hT : PowerSeries.map (keep T) W = W)
    (hd : d ∈ (coeff n (logOf (Z * W))).support) :
    ↑d.support ⊆ S ∨ ↑d.support ⊆ T := by
  rw [logOf_product hZ hW, map_add] at hd
  by_cases h : d ∈ (coeff n (logOf Z)).support
  · exact Or.inl (log_support_of_keep hZ hS h)
  · right
    refine log_support_of_keep (n := n) hW hT ?_
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.notMem_support_iff.mp h, zero_add] at hd
    exact MvPolynomial.mem_support_iff.mpr hd

end PEPSProofs.AmplitudeFinitePowers

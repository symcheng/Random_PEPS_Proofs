import PEPSProofs.GaugeGroupingBoundaryShellAdmissibility
import TNLean.PEPS.GraphOpenRegionContraction

/-! The exact open contraction of the native boundary shell. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Shell (a b h w s : ℕ) := (gaugeReferenceShell a b h w s : Finset (TorusVertex L L))
private abbrev ShellSite (a b h w s : ℕ) := {v : TorusVertex L L // v ∈ Shell (L := L) a b h w s}
private abbrev ShellIncident (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionIncidentEdge (Shell (L := L) a b h w s) e}
private abbrev ShellBoundary (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Shell (L := L) a b h w s) e}

/-- Read the labels on the outermost bonds of the native boundary paths. -/
noncomputable def nativeBoundaryShellOuterLabels {a b h w s d : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (θ : ShellBoundary (L := L) a b h w s → Fin d) : RectangleBoundaryLeg h w → Fin d :=
  fun e ↦ θ ⟨rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, 0),
    rectangleBoundaryWireAtlas_boundary_shell hx hy hfit wfit hh hw hs e⟩

set_option maxHeartbeats 1200000 in
open Classical in
/-- The shell contributes a single term exactly when its outer labels are recorded in the
physical configuration and the boundary labels agree with the forced relay assignment. -/
theorem nativeReferenceShell_open_contraction {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (θ : ShellBoundary (L := L) a b h w (Nat.clog p d) → Fin d)
    (σ : ShellSite (L := L) a b h w (Nat.clog p d) → Fin p) :
    let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs θ
    let η := nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
    let ψ := nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
    graphOpenRegionNetwork (nativeReferenceShellTensor (p := p) (d := d) (by omega) (Nat.clog p d) hx hy)
      (Shell (L := L) a b h w (Nat.clog p d)) θ σ =
    if (∀ e : ShellBoundary (L := L) a b h w (Nat.clog p d),
        η ⟨e.val, isRegionBoundaryEdge_touches _ e.property⟩ = θ e) ∧ σ = ψ then 1 else 0 := by
  classical
  let s := Nat.clog p d
  let S := Shell (L := L) a b h w s
  let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs θ
  let η₀ := nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
  let ψ := nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
  let siteProduct (η : ShellIncident (L := L) a b h w s → Fin d)
      (φ : ShellSite (L := L) a b h w s → Fin p) :=
    ∏ v : ShellSite (L := L) a b h w s, nativeReferenceShellTensor (by omega) s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (φ v)
  let boundary (η : ShellIncident (L := L) a b h w s → Fin d)
      (e : ShellBoundary (L := L) a b h w s) :=
    η ⟨e.val, isRegionBoundaryEdge_touches S e.property⟩
  have hnonzero (η : ShellIncident (L := L) a b h w s → Fin d)
      (hθ : boundary η = θ) (hsite : siteProduct η σ ≠ 0) :
      η = η₀ ∧ σ = ψ := by
    have hη (v : ShellSite (L := L) a b h w s) : nativeReferenceShellTensor (by omega) s hx hy v.val
        (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0 :=
      fun hh' ↦ hsite (Finset.prod_eq_zero (Finset.mem_univ v) hh')
    have hχ (e : RectangleBoundaryLeg h w) :
        η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0) = χ e :=
      congrFun hθ ⟨rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, 0),
        rectangleBoundaryWireAtlas_boundary_shell hx hy hfit wfit hh hw hs e⟩
    exact ⟨nativeReferenceShellTensor_labels_unique (by omega) hx hy hfit wfit hh hw hs χ η σ hη hχ,
      nativeReferenceShellTensor_physical_unique hp hx hy hfit wfit hh hw hs χ η σ hη hχ⟩
  have hprod : siteProduct η₀ ψ = 1 :=
    Finset.prod_eq_one fun v _ ↦ nativeReferenceShellTensor_expected_eq_one hp hx hy hfit wfit hh hw hs χ v
  unfold graphOpenRegionNetwork
  rw [Finset.sum_eq_single η₀]
  · dsimp only
    by_cases hθ : boundary η₀ = θ
    · rw [ite_eq_left hθ]
      by_cases hσ : σ = ψ
      · have hh' : (∀ e : ShellBoundary (L := L) a b h w s, boundary η₀ e = θ e) ∧ ψ = ψ :=
          ⟨congrFun hθ, rfl⟩
        rw [hσ, ite_eq_left hh']
        exact hprod
      · have hz : siteProduct η₀ σ = 0 := by
          by_contra hn
          exact hσ (hnonzero η₀ hθ hn).2
        have hh' : ¬ ((∀ e : ShellBoundary (L := L) a b h w s, boundary η₀ e = θ e) ∧ σ = ψ) :=
          fun h ↦ hσ h.2
        rw [ite_eq_right hh']
        exact hz
    · have hh' : ¬ ((∀ e : ShellBoundary (L := L) a b h w s, boundary η₀ e = θ e) ∧ σ = ψ) :=
        fun h ↦ hθ (funext h.1)
      rw [ite_eq_right hθ, ite_eq_right hh']
  · intro η _ hne
    split
    · next hθ =>
      by_contra hn
      exact hne (hnonzero η hθ hn).1
    · rfl
  · simp

end PEPSProofs.GaugeGrouping

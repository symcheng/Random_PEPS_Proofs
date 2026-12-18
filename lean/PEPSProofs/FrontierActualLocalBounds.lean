import PEPSProofs.FrontierDetachedHaar
import PEPSProofs.FrontierInitialObservable
import PEPSProofs.FrontierLocalReduction

/-! The actual initial and detached deletion estimates for the Gaussian frontier. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

theorem observedErrorMean_active_detached (hp : 1 < p) (c : Cut G) (x : V)
    (hsel : 0 < (c.profile x).1) (h : c.freshNeighbors x = ∅) (U U' : Finset V)
    (hU : x ∈ U) (hU' : x ∈ U') :
    c.observedErrorMean (p := p) U U' ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) *
      (c.child x ∅ true).observedErrorMean (p := p) U U' := by
  let hx := c.root_not_removed x hsel
  rw [c.observedErrorMean_detached_eq x hx h hp U U' hU hU']
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hroot := (c.gaussianDetachedRootEnergy_integral_le (p := p) x hx h (by omega) hsel).2
  have htwo := (charges_decrease (by norm_num : (2 : ℝ) ≤ 2) hp2 hsel (c.profile x).2).1
  have htable := (charges_at_two (c.profile x).1 (c.profile x).2).1
  exact mul_le_mul_of_nonneg_right (hroot.trans (htwo.trans_eq htable))
    ((c.child x ∅ true).observedErrorMean_nonneg U U')

theorem localSectorBounds_of_active_contact (hp : 1 < p) (hdegree : ∀ x, G.degree x = 4)
    (U : Finset V) (w : V)
    (hContact : ∀ (c : Cut G) (x : V), x ∈ U → x ≠ w → 0 < (c.profile x).1 →
      (∀ v, (c.profile v).1 ≤ (c.profile x).1) → (c.freshNeighbors x).Nonempty →
      let E := fun d : Cut G ↦ d.observedErrorMean (p := p) U (insert w U)
      E c ≤ (Real.sqrt (c.matrixError x E) + Real.sqrt (c.scalarError x E)) ^ 2) :
    LocalSectorBounds w (fun c : Cut G ↦ c.observedErrorMean (p := p) U (insert w U)) := by
  refine localSectorBounds_of_active hp hdegree U w _ rfl ?_ hContact ?_
  · intro c
    exact c.observedErrorMean_initial p hp hdegree U (insert w U)
  · intro c x hx _ hsel h
    exact c.observedErrorMean_active_detached hp x hsel h U (insert w U) hx (Finset.mem_insert_of_mem hx)

end PEPSProofs.FrontierFive.Cut

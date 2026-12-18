import PEPSProofs.FrontierInactiveReadout

/-! Only selected active roots require analytic deletion estimates. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

theorem observedErrorMean_nonneg (c : Cut G) (U U' : Finset V) : 0 ≤ c.observedErrorMean (p := p) U U' :=
  integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem localSectorBounds_of_active (hp : 1 < p) (hdegree : ∀ x, G.degree x = 4) (U : Finset V) (w : V)
    (E : Cut G → ℝ) (hE : E = fun c : Cut G ↦ c.observedErrorMean (p := p) U (insert w U))
    (hInitial : ∀ c, E c ≤ 4 * (c.frontierWeight : ℝ))
    (hContact : ∀ c x, x ∈ U → x ≠ w → 0 < (c.profile x).1 →
      (∀ v, (c.profile v).1 ≤ (c.profile x).1) → (c.freshNeighbors x).Nonempty →
      E c ≤ (Real.sqrt (c.matrixError x E) + Real.sqrt (c.scalarError x E)) ^ 2)
    (hDetached : ∀ c x, x ∈ U → x ≠ w → 0 < (c.profile x).1 → c.freshNeighbors x = ∅ →
      E c ≤ (haar (c.profile x).1 (c.profile x).2 : ℝ) * E (c.child x ∅ true)) :
    LocalSectorBounds w E := by
  refine ⟨hInitial, ?_, ?_, ?_⟩
  · intro c hc
    simpa only [hE, c.observedErrorMean_empty hp U (insert w U) hc] using (le_refl (0 : ℝ))
  · intro c x hxw hsel hmax hnew
    by_cases hx : x ∈ U
    · exact hContact c x hx hxw hsel hmax hnew
    · have hx' : x ∉ insert w U := by simp [hxw, hx]
      have he : E c = 0 := by
        simpa only [hE] using c.observedErrorMean_of_common_inactive hp x U (insert w U) hsel hx hx'
      rw [he]
      exact sq_nonneg _
  · intro c x hxw hsel hnew
    by_cases hx : x ∈ U
    · exact hDetached c x hx hxw hsel hnew
    · have hx' : x ∉ insert w U := by simp [hxw, hx]
      have he : E c = 0 := by
        simpa only [hE] using c.observedErrorMean_of_common_inactive hp x U (insert w U) hsel hx hx'
      rw [he]
      exact mul_nonneg (Rat.cast_nonneg.mpr (haar_nonneg_of_mem _ (c.rootType_mem x (hdegree x) hsel)))
        (by rw [hE]; exact observedErrorMean_nonneg _ _ _)

end PEPSProofs.FrontierFive.Cut

import PEPSProofs.SignedLocalProductAverage
import PEPSProofs.SignedLocalProductConvergence
import PEPSProofs.SignedLocalProductMean

/-! The conditional sign argument on the actual torus. The geometric
input in `HasTubeTables` contains no estimator or success event. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory Filter Asymptotics
open TNLean.PEPS (torusGraph)
open QICLean.ComplexGaussian (linearField realField)
open scoped BigOperators Topology ENNReal

abbrev EndSigns (t : ℕ) := Fin t → Bool

abbrev NativeEndpoints (L t r : ℕ) [NeZero L] [Fact (1 < L)] :=
  EndpointTable (torusGraph L L) (fun _ ↦ Fin 2 → TorusLegs (Fin 2) → ℂ)
    r (EndSigns t) (EndSigns t)

/-- Each factor is fixed before sampling and sees a ball in the native
tensor array. Each product can have a different number of factors. -/
def IsLocalSum {L : ℕ} [NeZero L] [Fact (1 < L)] (K r : ℕ)
    (A : nativeTorusSamples L 2 2 → ℂ) : Prop :=
  ∃ m : Fin K → ℕ, ∃ f : (k : Fin K) → Fin (m k) → NativeTorusRows L 2 2 → ℂ,
    (∀ k i, Measurable (f k i)) ∧
    (∀ k i, IsLocal (torusGraph L L) r (T := fun _ ↦ Fin 2 → TorusLegs (Fin 2) → ℂ) (f k i)) ∧
    ∀ ω, A ω = ∑ k, ∏ i, f k i (nativeTorusGaussianRows ω)

/-- The factor measurability assumed in the paper suffices. -/
theorem IsLocalSum.measurable {L K r : ℕ} [NeZero L] [Fact (1 < L)]
    {A : nativeTorusSamples L 2 2 → ℂ} (h : IsLocalSum K r A) : Measurable A := by
  obtain ⟨m, f, hm, _, he⟩ := h
  have hrows : Measurable (fun ω : nativeTorusSamples L 2 2 ↦ nativeTorusGaussianRows ω) := by
    refine Measurable.of_eval fun v ↦ Measurable.of_eval fun s ↦
      Measurable.of_eval fun i ↦ ?_
    unfold nativeTorusGaussianRows
    apply Measurable.comp _ (measurable_pi_apply v)
    unfold linearField realField
    fun_prop
  rw [funext he]
  exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_prod _ fun i _ ↦
    (hm k i).comp hrows

/-- A finite family of measure-preserving changes of sample, reindexed
at each base point by the *resulting* signs. Off the exceptional set,
the actual squared norms obey the common two-sided Gram comparison. -/
def HasTubeTables {L : ℕ} [NeZero L] [Fact (1 < L)] (t r : ℕ)
    (B : Set (nativeTorusSamples L 2 2)) : Prop :=
  ∃ F : EndSigns t × EndSigns t → nativeTorusSamples L 2 2 → nativeTorusSamples L 2 2,
    (∀ i, MeasurePreserving (F i) (nativeTorusLaw L 2 2) (nativeTorusLaw L 2 2)) ∧
    ∀ᵐ ω ∂nativeTorusLaw L 2 2, ω ∉ B →
      ∃ (e : Equiv.Perm (EndSigns t × EndSigns t)) (E : NativeEndpoints L t r) (C₀ : ℝ),
        0 < C₀ ∧ (∀ x y, nativeTorusGaussianRows (F (e (x,y)) ω) = E.input x y) ∧
        ∀ x y, let ratio := nativeTorusSquaredNorm (E.input x y) /
          (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2)
        (1 - 1 / (10 * (t : ℝ))) ^ t ≤ ratio ∧ ratio ≤ (1 + 1 / (10 * (t : ℝ))) ^ t

/-- From an exceptional set of vanishing probability and a separated
Gram comparison on its complement, transfer the minor bound to the
original i.i.d. Gaussian law. No conditional density is assumed. -/
theorem native_success_of_tables (K t r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (B : ∀ n : ℕ, Set (nativeTorusSamples (n+1) 2 2))
    (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (hsmall : (fun n ↦ ((K n + 1 : ℕ) : ℝ) ^ 2) =o[atTop] (fun n ↦ Real.log (t n)))
    (hB : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hrare : Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real (B n)) atTop (𝓝 0))
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (htables : ∀ᶠ n in atTop, ∀ [Fact (1 < n+1)], HasTubeTables (t n) (r n) (B n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun _ ↦
    hb.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  have hhalf := half_pos hδ
  filter_upwards [eventually_gt_atTop 0, hB, htables,
    hrare.eventually (gt_mem_nhds hhalf), uniform_accuracy_lt K t ht hsmall hε hε' hhalf]
    with n hn hb htable hbad hminor
  let inst : Fact (1 < n+1) := ⟨by omega⟩
  let S := {ω | signedLocalRelativeError n (A n) ω < ε}
  have hs : MeasurableSet S := by
    have hz := measurable_nativeTorusSquaredNorm_gaussianRows (L := n+1) (D := 2) (p := 2)
    exact measurableSet_lt (((hlocal n).measurable.div
      (Complex.continuous_ofReal.measurable.comp hz)).sub measurable_const).norm measurable_const
  obtain ⟨F, hF, hg⟩ := htable
  refine lt_of_le_of_lt (success_le_of_symmetries F hF hs hb hhalf.le ?_) ?_
  · filter_upwards [hg] with ω hω
    intro hw
    obtain ⟨e, E, C₀, hC₀, hE, hZ⟩ := hω hw
    let M := Matrix.of fun x y ↦ A n (F (e (x,y)) ω)
    let Z := fun x y ↦ nativeTorusSquaredNorm (E.input x y)
    have hM : M.rank ≤ K n := by
      obtain ⟨m, f, _, hf, he⟩ := hlocal n
      refine rank_le E m f hf M fun x y ↦ ?_
      simp only [M, Matrix.of_apply, he, hE]
    refine le_trans (le_of_eq ?_) (hminor M hM Z C₀ hC₀ hZ).le
    rw [← Finset.expect_product' Finset.univ Finset.univ (accurate M Z ε),
      Finset.univ_product_univ]
    symm
    refine Fintype.expect_equiv e _ _ fun p ↦ ?_
    rcases p with ⟨x,y⟩
    simp only [accurate, S, Set.indicator, Set.mem_ofPred_eq, signedLocalRelativeError,
      Pi.one_apply, hE, M, Matrix.of_apply, Z]
    congr 1
  · exact (add_lt_add_right hbad _).trans_eq (add_halves δ)

end PEPSProofs.SignedLocalProduct

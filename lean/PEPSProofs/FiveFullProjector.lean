import PEPSProofs.FixedObservableProbability
import PEPSProofs.FixedObservableUniform
import PEPSProofs.FiveFullTorusBridge
import PEPSProofs.TorusMultiBallCost

/-! Product projector estimates on the original Gaussian torus. -/

open MeasureTheory
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_pure)
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} [NeZero p]

theorem projectorReadoutRatio_ae_eq (X : Finset V) (φ : X → Fin p → ℂ)
    (hp : 1 < p) (hD : D ≠ 0) (U : Finset V) (hU : Disjoint U X) :
    let c := exteriorCut G X
    let d := exteriorCut G (∅ : Finset V)
    let ψ : d.removed → Fin p → ℂ := fun v _ ↦ False.elim (Finset.notMem_empty v.val v.property)
    ∀ᵐ x ∂gaussianGraphLaw G D p,
      c.gaussianCutFillReadout c φ U x / c.gaussianCutFillReadout d ψ U x =
      partialContraction (c.projectedGaussianRows φ x) (U ∪ X) /
        partialContraction (gaussianGraphRows x) (U ∪ X) := by
  intro c d ψ
  have hEmpty (x : gaussianGraphSamples G D p) : d.projectedGaussianRows ψ x = gaussianGraphRows x := by
    funext v
    exact d.projectedSiteRows_remaining _ ψ ⟨v, Finset.notMem_empty _⟩
  have hOff (x : gaussianGraphSamples G D p) :
      partialContraction (c.projectedGaussianRows φ x) U = partialContraction (gaussianGraphRows x) U := by
    unfold partialContraction
    congr 3
    funext v
    by_cases hv : v ∈ U
    · have hv' : v ∉ c.removed := fun hx ↦ Finset.disjoint_left.mp hU hv hx
      have hrows := c.projectedSiteRows_remaining (gaussianGraphRows x) φ ⟨v, hv'⟩
      simp only [activityOperators, hv, ite_true, activeGram, Cut.projectedGaussianRows, hrows]
    · simp only [activityOperators, hv, ite_false]
  filter_upwards [c.gaussianCutFillReadout_ae_eq c φ (Finset.Subset.refl _) hp hD U hU,
    c.gaussianCutFillReadout_ae_eq d ψ (Finset.empty_subset X) hp hD U hU,
    gaussianGraph_partialContraction_ae_pos (G := G) (D := D) (p := p) hD hp] with x hn hd hpos
  rw [hn, hd, hOff, hEmpty, div_div_div_cancel_right₀ (hpos U).ne']
  rfl

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [Fact (2 < L)] in
theorem centers_subset_torusMultiBall (X : Finset (TorusVertex L L)) (r : ℕ) :
    X ⊆ torusMultiBall X r := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [torusPrefixBall]⟩

theorem torusMultiBall_complement_distance (X : Finset (TorusVertex L L)) (r : ℕ)
    (w : TorusVertex L L) (hw : w ∉ torusMultiBall X r) (x : TorusVertex L L) (hx : x ∈ X) :
    r + 1 ≤ (torusGraph L L).dist w x := by
  classical
  have h : w ∉ torusPrefixBall x r := fun h ↦ hw (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  have hr : ¬ (torusGraph L L).edist x w ≤ (r : ℕ∞) := by simpa [torusPrefixBall] using h
  have hconn : (torusGraph L L).Connected := torusGraph_connected
  rw [← (hconn.preconnected x w).coe_dist_eq_edist] at hr
  have hdist : r < (torusGraph L L).dist x w := by exact_mod_cast lt_of_not_ge hr
  rw [SimpleGraph.dist_comm]
  omega


/-- Local counted contraction at a prescribed multi-ball radius. -/
noncomputable def torusProjectorEstimateAtRadius (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (r : ℕ) (A : SquareTorusRows L D p) : Arithmetic ℝ :=
  let U := torusMultiBall X r \ X
  if hX : X.Nonempty then
    TorusArithmetic.fixedClusterBornArithmetic (exteriorCut (torusGraph L L) X) hX r A φ U
      Finset.sdiff_subset
  else pure 1

theorem torusProjectorEstimateAtRadius_run (hD : D ≠ 0) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (r : ℕ) (A : SquareTorusRows L D p) :
    let B := torusMultiBall X r
    (torusProjectorEstimateAtRadius X φ r A).run.1 =
      partialContraction ((exteriorCut (torusGraph L L) X).projectedSiteRows A φ) B /
        partialContraction A B := by
  classical
  intro B
  let c := exteriorCut (torusGraph L L) X
  have hBX : (B \ X) ∪ X = B := Finset.sdiff_union_of_subset (centers_subset_torusMultiBall X r)
  unfold torusProjectorEstimateAtRadius
  dsimp only
  split
  · rename_i hX
    rw [TorusArithmetic.run_fixedClusterBornArithmetic c hX r A φ (B \ X)
      Finset.sdiff_subset hD]
    change partialContraction (c.projectedSiteRows A φ) ((B \ X) ∪ X) /
        partialContraction A ((B \ X) ∪ X) = _
    rw [hBX]
  · rename_i hX
    have hX₀ : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    rw [TorusArithmetic.run_fixedClusterBorn_empty c hX₀ r A φ (B \ X)
      Finset.sdiff_subset hD]
    change partialContraction (c.projectedSiteRows A φ) ((B \ X) ∪ X) /
        partialContraction A ((B \ X) ∪ X) = _
    rw [hBX]

noncomputable def fiveProjectorEstimate (X : Finset (TorusVertex L L)) {m : ℕ}
    (φ : X → Fin p → ℂ) (ε η : ℝ) (A : SquareTorusRows L 5 p) : Arithmetic ℝ :=
  torusProjectorEstimateAtRadius X φ (fiveFixedReadoutRadius (Fintype.card (TorusVertex L L)) p m ε η) A

theorem fiveProjectorEstimate_run (X : Finset (TorusVertex L L)) {m : ℕ}
    (φ : X → Fin p → ℂ) (ε η : ℝ) (A : SquareTorusRows L 5 p) :
    let r := fiveFixedReadoutRadius (Fintype.card (TorusVertex L L)) p m ε η
    let B := torusMultiBall X r
    (fiveProjectorEstimate X (m := m) φ ε η A).run.1 =
      partialContraction ((exteriorCut (torusGraph L L) X).projectedSiteRows A φ) B /
        partialContraction A B :=
  torusProjectorEstimateAtRadius_run (by decide : 5 ≠ 0) X φ _ A

theorem torusProjectorEstimate_probability_of_exteriorDecay (hp : 1 < p) (hD : D ≠ 0)
    {m : ℕ} {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p m C β)
    (X : Finset (TorusVertex L L)) (hm : X.card ≤ m)
    (φ : X → Fin p → ℂ) (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let q := fun x ↦ projectedStateNorm (c.cutWavefunction (gaussianGraphRows x)) φ /
      observableStateNorm (c.cutWavefunction (gaussianGraphRows x))
    let r := prefixRadius (Fintype.card (TorusVertex L L)) (2 * fixedReadoutConstant D p m C) (2 * (β / 4)) ε η
    μ.real {x | |(torusProjectorEstimateAtRadius X φ r (gaussianGraphRows x)).run.1 - q x| > ε * q x} ≤ η := by
  classical
  intro c μ q r
  let d := exteriorCut (torusGraph L L) (∅ : Finset (TorusVertex L L))
  let ψ : d.removed → Fin p → ℂ := fun v _ ↦ False.elim (Finset.notMem_empty v.val v.property)
  have hψ : ∀ w, ∑ s, Complex.normSq (ψ w s) = 1 := fun w ↦ False.elim (Finset.notMem_empty w.val w.property)
  let B := torusMultiBall X r
  have hB : (B \ X) ∪ X = B := Finset.sdiff_union_of_subset (centers_subset_torusMultiBall X r)
  have hFull : (Finset.univ \ X) ∪ X = (Finset.univ : Finset (TorusVertex L L)) :=
    Finset.sdiff_union_of_subset (Finset.subset_univ X)
  have h := gaussianFixedReadout_ratio_probability_of_exteriorDecay hp hD torus_degree_four Fintype.card_pos X hm hC hβ hlocal
    c d φ ψ (Finset.Subset.refl _) (Finset.empty_subset X) hφ hψ (torusMultiBall X)
    (centers_subset_torusMultiBall X) (torusMultiBall_complement_distance X) hε hη
  let full := fun (x : gaussianGraphSamples (torusGraph L L) D p) ↦ c.gaussianCutFillReadout c φ (Finset.univ \ X) x /
    c.gaussianCutFillReadout d ψ (Finset.univ \ X) x
  let approx := fun (x : gaussianGraphSamples (torusGraph L L) D p) ↦ c.gaussianCutFillReadout c φ (B \ X) x /
    c.gaussianCutFillReadout d ψ (B \ X) x
  have heqFull : ∀ᵐ x ∂μ, full x = q x := by
    filter_upwards [projectorReadoutRatio_ae_eq (D := D) X φ hp hD
      (Finset.univ \ X) Finset.sdiff_disjoint] with x hx
    rw [show full x = _ from hx, hFull]
    let A := gaussianGraphRows x
    let M := (p : ℝ) ^ Fintype.card (TorusVertex L L) *
      (D : ℝ) ^ Fintype.card (ManyBody.Edge (torusGraph L L))
    have hM : M ≠ 0 := by
      dsimp only [M]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne p)) (pow_ne_zero _ (by exact_mod_cast hD))
    change partialContraction (c.projectedSiteRows A φ) Finset.univ / partialContraction A Finset.univ =
      projectedStateNorm (c.cutWavefunction A) φ / observableStateNorm (c.cutWavefunction A)
    have hnum : projectedStateNorm (c.cutWavefunction A) φ =
        M * partialContraction (c.projectedSiteRows A φ) Finset.univ :=
      (c.graphSquaredNorm_projectedSiteRows A φ).symm.trans
        (graphSquaredNorm_eq_partialContraction (c.projectedSiteRows A φ) (NeZero.ne p) hD)
    have hden : observableStateNorm (c.cutWavefunction A) =
        M * partialContraction A Finset.univ :=
      (c.observableStateNorm_cutWavefunction A).trans
        (graphSquaredNorm_eq_partialContraction A (NeZero.ne p) hD)
    exact (mul_div_mul_left _ _ hM).symm.trans (congrArg₂ (· / ·) hnum.symm hden.symm)
  have heqApprox : ∀ᵐ x ∂μ, approx x =
      (torusProjectorEstimateAtRadius X φ r (gaussianGraphRows x)).run.1 := by
    filter_upwards [projectorReadoutRatio_ae_eq (D := D) X φ hp hD (B \ X)
      Finset.sdiff_disjoint] with x hx
    rw [show approx x = _ from hx, hB, torusProjectorEstimateAtRadius_run hD]
    rfl
  have hEvents : {x | |(torusProjectorEstimateAtRadius X φ r (gaussianGraphRows x)).run.1 - q x| > ε * q x}
      =ᵐ[μ] {x | |approx x - full x| > ε * full x} := by
    filter_upwards [heqFull, heqApprox] with x hx hy
    simp only [hx, hy]
  change (μ _).toReal ≤ η
  rw [measure_congr hEvents]
  exact h

/-- The local evaluator estimates the actual Born probability on the original
torus law, given the local sector estimates for that law. -/
theorem fiveProjectorEstimate_probability (hp : 1 < p) (hlocal : FiveFullLocalSectorEstimates L p)
    (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (φ : X → Fin p → ℂ) (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) 5 p
    let q := fun x ↦ projectedStateNorm (c.cutWavefunction (gaussianGraphRows x)) φ /
      observableStateNorm (c.cutWavefunction (gaussianGraphRows x))
    μ.real {x | |(fiveProjectorEstimate X (m := m) φ ε η (gaussianGraphRows x)).run.1 - q x| > ε * q x} ≤ η := by
  have h := torusProjectorEstimate_probability_of_exteriorDecay hp (by decide : 5 ≠ 0)
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 100)
    (fiveFixedExteriorDecay_of_localSectorBounds hp torus_degree_four m hlocal) X hm φ hφ hε hη
  simpa only [fiveProjectorEstimate, fiveFixedReadoutRadius, fiveFixedReadoutConstant,
    show (1 / 100 : ℝ) / 4 = 1 / 400 by norm_num] using h

/-- The counted projector evaluator with the common logarithmic error budget. -/
noncomputable def torusProjectorEstimate (K β : ℝ) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (ε η : ℝ) (A : SquareTorusRows L D p) : Arithmetic ℝ :=
  torusProjectorEstimateAtRadius X φ (prefixRadius (Fintype.card (TorusVertex L L)) K (2 * β) ε η) A

theorem torusProjectorEstimateAtRadius_exact_cost (hD : D ≠ 0) (X : Finset (TorusVertex L L))
    (φ : X → Fin p → ℂ) (r : ℕ) (A : SquareTorusRows L D p) :
    let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r D p else 0
    (torusProjectorEstimateAtRadius X φ r A).run.2 = Multiplicative.ofAdd k := by
  classical
  intro k
  unfold torusProjectorEstimateAtRadius
  dsimp only
  split
  · rename_i hX
    rw [TorusArithmetic.run_fixedClusterBornArithmetic (exteriorCut (torusGraph L L) X) hX r A φ
      (torusMultiBall X r \ X) Finset.sdiff_subset hD]
    simp [k, hX, exteriorCut]
  · rename_i hX
    rw [run_pure]
    simp [k, hX]

noncomputable def torusProjectorCostBound (N D p m : ℕ) (K β ε η : ℝ) : ℝ :=
  let a := 16 * m
  let b := 24 * m + 8
  let exponent := 2 * a * Real.log D / (2 * β)
  ((3 * p * m + 6 * p + 21) * (D : ℝ) ^ (a + b) * prefixRadiusFactor K (2 * β) ^ exponent) *
    ((N : ℝ) / (ε * η)) ^ exponent

theorem torusProjectorEstimate_count (hD : 2 ≤ D) {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (φ : X → Fin p → ℂ) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (A : SquareTorusRows L D p) :
    ((torusProjectorEstimate K β X φ ε η A).run.2.toAdd : ℝ) ≤
      torusProjectorCostBound (Fintype.card (TorusVertex L L)) D p m K β ε η := by
  classical
  let N := Fintype.card (TorusVertex L L)
  let a := 16 * m
  let b := 24 * m + 8
  let r := prefixRadius N K (2 * β) ε η
  let exponent := 2 * a * Real.log D / (2 * β)
  have hD' : D ≠ 0 := by omega
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hcount : (torusProjectorEstimate K β X φ ε η A).run.2.toAdd ≤
      (3 * p * m + 6 * p + 21) * D ^ (a * r + b) := by
    change (torusProjectorEstimateAtRadius X φ r A).run.2.toAdd ≤ _
    rw [torusProjectorEstimateAtRadius_exact_cost hD']
    split
    · rename_i hX
      change TorusArithmetic.fixedClusterBornCount X r D p ≤ _
      have hL : 3 ≤ L := by
        have h : 2 < L := Fact.out
        omega
      have hNat : 8 * (m * (2 * r + 3)) + 8 = a * r + b := by dsimp only [a, b]; ring
      simpa only [hNat] using
        (TorusArithmetic.fixedClusterBornCount_le_of_card_le X hX hL r hD hm)
    · exact Nat.zero_le _
  have hpow := prefix_radius_power_le (show 0 < N from Fintype.card_pos)
    hK (show 0 < 2 * β by positivity) hε hε1 hη hη1 hDR a b
  have hcast : ((torusProjectorEstimate K β X φ ε η A).run.2.toAdd : ℝ) ≤
      (3 * p * m + 6 * p + 21) * (D : ℝ) ^ (a * r + b) := by exact_mod_cast hcount
  exact hcast.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by
    dsimp only [torusProjectorCostBound, exponent, N, a, b]
    ring))

theorem fiveProjectorEstimate_count (X : Finset (TorusVertex L L)) {m : ℕ} (hm : X.card ≤ m)
    (φ : X → Fin p → ℂ) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (A : SquareTorusRows L 5 p) :
    let N := Fintype.card (TorusVertex L L)
    let K := 2 * fiveFixedReadoutConstant p m
    let β := 2 * (1 / 400 : ℝ)
    let a := 16 * m
    let b := 24 * m + 8
    let exponent := 2 * a * Real.log 5 / β
    ((fiveProjectorEstimate X (m := m) φ ε η A).run.2.toAdd : ℝ) ≤
      ((3 * p * m + 6 * p + 21) * (5 : ℝ) ^ (a + b) * prefixRadiusFactor K β ^ exponent) *
        ((N : ℝ) / (ε * η)) ^ exponent :=
  torusProjectorEstimate_count (D := 5) (by decide)
    (mul_pos (by norm_num : (0 : ℝ) < 2) (fiveFixedReadoutConstant_pos p m))
    (by norm_num : (0 : ℝ) < 1 / 400) X hm φ hε hε1 hη hη1 A

end PEPSProofs.FrontierFive

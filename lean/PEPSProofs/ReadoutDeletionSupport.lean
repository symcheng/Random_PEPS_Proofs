import PEPSProofs.ReadoutDeletionSupportIndependence
import PEPSProofs.ReadoutRootActivity

/-! Put the activity bound, both native denominator bounds and the
exterior history weight together for a single actual root support. -/

open MeasureTheory
open scoped ENNReal BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem weightedGramReadout_measurable (w : V → Fin 2 → ℝ)
    (v : V) (i j : SiteIndex G D v) :
    Measurable (fun x : gaussianGraphSamples G D 2 ↦ weightedGram (gaussianGraphRows x) w v i j) := by
  simp only [weightedGram, Matrix.of_apply]
  fun_prop

theorem sharpRootActivity_measurable (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    Measurable (fun x : gaussianGraphSamples G D 2 ↦ sharpRootActivity (gaussianGraphRows x) q h B S v a) := by
  let M (x : gaussianGraphSamples G D 2) := weightedOperators (gaussianGraphRows x) (effectWeight q h) Finset.univ
  let K (x : gaussianGraphSamples G D 2) := weightedGram (gaussianGraphRows x) (fun _ ↦ flipWeight 0 a) v
  let O (x : gaussianGraphSamples G D 2) := replicaActivity (M x) B (S.erase v) v (K x)
  have hM (u : V) (i j : SiteIndex G D u) : Measurable (fun x ↦ M x u i j) := by
    simpa only [M, weightedOperators, Finset.mem_univ, ite_true] using
      weightedGramReadout_measurable (effectWeight q h) u i j
  have hK (i j : SiteIndex G D v) : Measurable (fun x ↦ K x i j) :=
    weightedGramReadout_measurable (fun _ ↦ flipWeight 0 a) v i j
  have hO (u : V) (i j : ReplicaIndex G D u) : Measurable (fun x ↦ O x u i j) := by
    by_cases huv : u = v
    · subst u
      simp only [O, replicaActivity, Function.update_self, Matrix.sub_apply, replicaTensor, Matrix.of_apply]
      exact ((hK i.1 j.1).mul (hM v i.2 j.2)).sub ((hM v i.1 j.1).mul (hK i.2 j.2))
    · by_cases hu : u ∈ S.erase v
      · by_cases hB : u ∈ B
        · simp only [O, replicaActivity, Function.update_of_ne huv, hu, hB, ite_true,
            Matrix.sub_apply, replicaTensor, Matrix.of_apply]
          exact ((hM u i.1 j.1).mul (hM u i.2 j.2)).sub measurable_const
        · simp only [O, replicaActivity, Function.update_of_ne huv, hu, hB, ite_true, ite_false,
            Matrix.sub_apply, replicaTensor, Matrix.of_apply]
          exact ((hM u i.1 j.1).mul measurable_const).sub measurable_const
      · simp only [O, replicaActivity, Function.update_of_ne huv, hu, ite_false]
        exact measurable_const
  have hm : Measurable (fun x ↦ normalizedReplicaContraction (O x)) := by
    simp only [normalizedReplicaContraction, replicaContraction]
    exact (Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
      Finset.measurable_fun_prod _ fun u _ ↦ hO u (replicaAtSite u k) (replicaAtSite u l)).div_const _
  exact Complex.continuous_re.measurable.comp hm

theorem sharpRootActivity_agree {q : ℝ} (hq : q < 1 / 2)
    (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a : Fin 2)
    (hv : v ∈ S) (hv' : h v = none) {x y : gaussianGraphSamples G D 2}
    (hxy : ∀ w ∈ S, x w = y w) :
    sharpRootActivity (gaussianGraphRows x) q h B S v a =
      sharpRootActivity (gaussianGraphRows y) q h B S v a := by
  have hRows (w : V) (hw : w ∈ S) : gaussianGraphRows x w = gaussianGraphRows y w := by
    funext s i
    simp only [gaussianGraphRows, hxy w hw]
  have hEq := rootActivity_congr (gaussianGraphRows x) (gaussianGraphRows y) q h B S v a hv hRows
  rw [rootActivity_eq_sharpRootActivity_factor _ _ _ _ _ _ _ hv',
    rootActivity_eq_sharpRootActivity_factor _ _ _ _ _ _ _ hv'] at hEq
  exact mul_left_cancel₀ (by linarith) hEq

def deletionSharpActivity (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) (x : gaussianGraphSamples G D 2) : ℝ≥0∞ :=
  ENNReal.ofReal |sharpRootActivity (gaussianGraphRows x) q h B S v a|

theorem deletionSharpActivity_measurable (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    Measurable (deletionSharpActivity (G := G) (D := D) q h B S v a) :=
  (continuous_abs.measurable.comp (sharpRootActivity_measurable q h B S v a)).ennreal_ofReal

theorem readoutExterior_activity_second_eq {q : ℝ} (hq : q < 1 / 2)
    (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a : Fin 2) (hv : v ∈ S) (hv' : h v = none) :
    let W := deletionExteriorHistoryDensity (G := G) (D := D) q h S
    let T := deletionSharpActivity (G := G) (D := D) q h B S v a
    let μ := gaussianGraphLaw G D 2
    (∫⁻ x, W x * T x ^ (2 : ℕ) ∂μ) = (∫⁻ x, T x ^ (2 : ℕ) ∂μ) * ∫⁻ x, W x ∂μ := by
  intro W T μ
  let ι := gaussianGraphSiteLaw G D 2
  let _ (v : V) : IsProbabilityMeasure (ι v) :=
    inferInstanceAs (IsProbabilityMeasure (QICLean.ComplexGaussian.law (Fin 2 × Fin (Fintype.card (SiteIndex G D v)))))
  have hT : Measurable (fun x ↦ T x ^ (2 : ℕ)) := (deletionSharpActivity_measurable _ _ _ _ _ _).pow_const 2
  have hW : Measurable W := deletionExteriorHistoryDensity_measurable _ _ _
  have hT' (x y : gaussianGraphSamples G D 2) (hxy : ∀ u ∈ S, x u = y u) :
      T x ^ (2 : ℕ) = T y ^ (2 : ℕ) := by
    simp only [T, deletionSharpActivity, sharpRootActivity_agree hq h B S v a hv hv' hxy]
  have hS : Disjoint S (componentExterior G S) :=
    Finset.disjoint_left.mpr fun u hs hc ↦ (mem_componentExterior G S u).mp hc |>.1 hs
  have hF := readout_lintegral_mul_of_disjoint_sites ι S (fun x ↦ T x ^ (2 : ℕ)) W hT hW hT'
    (deletionExteriorHistoryDensity_outside q h S S hS)
  exact (lintegral_congr fun _ ↦ mul_comm _ _).trans hF

/-- A single sharp root contribution is bounded by the unweighted
activity moment and both native conditional deletion costs. -/
theorem sharpExteriorContribution_lintegral_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (P : SeedGraphPath (G := G)) (n : ℕ) (h : V → Option (Fin 2)) (B S : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hv' : h v = none)
    (tail : NativeDeletionPlan G (n + 1) ((Finset.univ : Finset V) \ P.sites) (componentExterior G S))
    (ball : NativeDeletionPlan G (n + 1) B (B ∩ componentExterior G S)) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionSharpActivity q h B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw G (n + 1) 2) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw G (n + 1) 2) ≤
      (A ^ (1 / 2 : ℝ) *
        ((nativePathConditionalCost (n + 1) * tail.cost (fun _ ↦ none)) ^ (1 / 2 : ℝ) *
          (ball.cost h) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
        ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G (n + 1) 2 := by
  let T := deletionSharpActivity (G := G) (D := n + 1) q h B S v a
  have hTm : Measurable T := deletionSharpActivity_measurable q h B S v a
  have hWeighted :
      (∫⁻ x, deletionExteriorHistoryDensity q h S x * T x ^ (2 : ℕ) ∂gaussianGraphLaw G (n + 1) 2) ≤
        A * ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G (n + 1) 2 := by
    rw [readoutExterior_activity_second_eq hq₁ h B S v a hv hv']
    exact mul_le_mul_of_nonneg_right hAct zero_le
  have hBound := readoutExterior_joint_bound hq (by linarith : q < 1) P n h B S tail ball T hTm A hWeighted
  refine (lintegral_congr ?_).trans_le hBound
  intro x
  have hpos (h' : V → Option (Fin 2)) (U : Finset V) :
      0 ≤ contraction (gaussianGraphRows x) q h' U := contraction_nonneg _ hq.le (by linarith) _ _
  unfold sharpExteriorContribution deletionExteriorHistoryDensity deletionForwardRatio deletionContraction T deletionSharpActivity
  rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hExt : 0 ≤ exteriorHistoryDensity (gaussianGraphRows x) q h S :=
    div_nonneg (hpos h _) (hpos (fun _ ↦ none) _)
  rw [ENNReal.ofReal_mul hExt,
    ENNReal.ofReal_mul (div_nonneg (hpos (fun _ ↦ none) _) (hpos (fun _ ↦ none) _))]
  ac_rfl

end PEPSProofs.ReadoutBorn

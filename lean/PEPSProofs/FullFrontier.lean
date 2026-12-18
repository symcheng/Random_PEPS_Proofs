import PEPSProofs.FullObservables

/-! Low-bond-dimension norm approximation on the original Gaussian torus. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs.FrontierFive

/-- Bond dimension two needs at least four physical rows; bonds three
through five need at least three. -/
def FullFrontierDimensions (p D : ℕ) : Prop :=
  (D = 2 ∧ 4 ≤ p) ∨ (3 ≤ D ∧ D ≤ 5 ∧ 3 ≤ p)

private theorem FullFrontierDimensions.toObservables {p D : ℕ} (h : FullFrontierDimensions p D) :
    FullObservablesDimensions p D := by
  unfold FullObservablesDimensions
  rcases h with h | h <;> omega

/-- The exponent is a natural number depending only on the fixed dimensions
and their proved decay exponent. -/
noncomputable def fullFrontierNormCostBound (N D p : ℕ) (c ε η : ℝ) : ℝ :=
  let A := uniformNormCostBound 1 D p (fullExteriorConstant D 1) c 1 1
  let k := ⌈2 * (64 * Real.log D / c)⌉₊
  A * N * ((N : ℝ) / (ε * η)) ^ k

private theorem uniformNormCostBound_le_fullFrontier (N D p : ℕ) (c ε η : ℝ)
    (hx : 1 ≤ (N : ℝ) / (ε * η)) :
    uniformNormCostBound N D p (fullExteriorConstant D 1) c ε η ≤ fullFrontierNormCostBound N D p c ε η := by
  unfold fullFrontierNormCostBound uniformNormCostBound
  dsimp only
  simp only [Nat.cast_one, mul_one, div_one, Real.one_rpow, ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _))
  have hfactor : 0 ≤ prefixRadiusFactor (((p : ℝ) / (p - 1)) * fullExteriorConstant D 1) c :=
    zero_le_one.trans (le_max_left _ _)
  positivity

/-- The trace-distance and log cross-ratio bounds share constants that
are uniform over the torus size and the retained set. -/
structure FullFrontierGuarantees (L D p : ℕ)
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (C c : ℝ) : Prop where
  response :
    ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
      let μ := gaussianGraphLaw (torusGraph L L) D p
      let Q := gaussianGraphCrossRatio (G := torusGraph L L) (D := D) (p := p) U v w
      let d := (torusGraph L L).dist v w
      Integrable (fun x ↦ |Real.log (Q x)|) μ ∧
        Integrable (gaussianCavityDistance U (insert w U) v) μ ∧
        (∫ x, |Real.log (Q x)| ∂μ) ≤ C * Real.exp (-c * d) ∧
        (∫ x, gaussianCavityDistance U (insert w U) v x ∂μ) ≤ C * Real.exp (-c * d)
  norm :
    ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
      ∃ evaluate : SquareTorusRows L D p → Arithmetic ℝ,
        Circuit.NormEval evaluate ∧
        (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ fullFrontierNormCostBound (L * L) D p c ε η) ∧
        (gaussianGraphLaw (torusGraph L L) D p).real {x |
          |(evaluate (gaussianGraphRows x)).run.1 / graphSquaredNorm (gaussianGraphRows x) - 1| > ε} ≤ η

theorem singleSite_le_of_exteriorDecay {L D p : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] {C c : ℝ}
    (hlocal : FixedExteriorDecay (torusGraph L L) D p 1 C c)
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    (∫ x, gaussianCavityDistance U (insert w U) v x ∂gaussianGraphLaw (torusGraph L L) D p) ≤
      C * Real.exp c * Real.exp (-c * ((torusGraph L L).dist v w : ℝ)) := by
  let G := torusGraph L L
  let d := G.dist v w
  have hconn : G.Connected := torusGraph_connected
  have hd : 0 < d := hconn.pos_dist_of_ne hvw
  have hdist (x) (hx : x ∈ ({v} : Finset (TorusVertex L L))) : d - 1 + 1 ≤ G.dist w x := by
    rw [Finset.mem_singleton.mp hx, SimpleGraph.dist_comm]
    change d - 1 + 1 ≤ d
    omega
  have h := hlocal {v} U w (by simp) (Finset.disjoint_singleton_right.mpr hv) hw
    (by simpa only [Finset.mem_singleton] using hvw.symm) (d - 1) hdist
  have hcut (x : gaussianGraphSamples G D p) :
      gaussianCavityDistance U (insert w U) v x =
        (exteriorCut G {v}).gaussianCutStateDistance U (insert w U) x :=
    (gaussianCavityDistance_eq_singletonCut v U (insert w U) x).trans
      ((exteriorCut G {v}).gaussianCutStateDistance_symm (insert w U) U x)
  simp_rw [hcut]
  refine h.trans_eq ?_
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The manuscript's low-bond-dimension norm theorem, `fd:thm:fullfrontier`.
The constants are chosen before the torus size, retained set and tolerances. -/
theorem fullFrontier (D p : ℕ) (hdim : FullFrontierDimensions p D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, ∀ hL : 3 ≤ L,
      letI : NeZero L := ⟨by omega⟩
      letI : Fact (1 < L) := ⟨by omega⟩
      letI : Fact (2 < L) := ⟨by omega⟩
      FullFrontierGuarantees L D p C c := by
  let c := fullExteriorExponent D
  let C₀ := fullExteriorConstant D 1
  let K := 2 * ((p : ℝ) / (p - 1))
  have hc : 0 < c := fullExteriorExponent_pos D
  have hC : 0 < C₀ := fullExteriorConstant_pos D 1
  have hp : 2 ≤ p := by rcases hdim with h | h <;> omega
  have hD : 2 ≤ D := by rcases hdim with h | h <;> omega
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨(K + 1) * (C₀ * Real.exp c), c, mul_pos (by positivity) (by positivity), hc, ?_⟩
  intro L hL
  let _ : NeZero L := ⟨by omega⟩
  let _ : Fact (1 < L) := ⟨by omega⟩
  let _ : Fact (2 < L) := ⟨by omega⟩
  let G := torusGraph L L
  have hlocal : FixedExteriorDecay G D p 1 C₀ c :=
    fullObservables_fixedExteriorDecay hdim.toObservables torus_degree_four 1
  constructor
  · intro U v w hvw hv hw
    let d := G.dist v w
    let b := C₀ * Real.exp c * Real.exp (-c * d)
    have hb : 0 ≤ b := by unfold b; positivity
    have htr : (∫ x, gaussianCavityDistance U (insert w U) v x ∂gaussianGraphLaw G D p) ≤ b :=
      singleSite_le_of_exteriorDecay hlocal U v w hvw hv hw
    obtain ⟨_, hlog, hQ⟩ := gaussianGraph_crossRatio_bound (G := G) (D := D) (p := p)
      (by omega) (by omega) U v w hv hvw
    have hv' : v ∉ insert w U := by simp [hvw, hv]
    have hInt := integrable_gaussianCavityDistance (G := G) (D := D) (p := p)
      (by omega) (by omega) U (insert w U) v hv hv'
    dsimp only
    rw [mul_assoc]
    refine ⟨hlog, hInt, ?_, htr.trans (le_mul_of_one_le_left hb (by linarith))⟩
    have habs : 0 ≤ ∫ x, |gaussianGraphCrossRatio U v w x - 1| ∂gaussianGraphLaw G D p :=
      integral_nonneg fun x ↦ abs_nonneg _
    exact (le_add_of_nonneg_left habs).trans (hQ.trans ((mul_le_mul_of_nonneg_left htr hK).trans
      (mul_le_mul_of_nonneg_right (by linarith) hb)))
  · intro ε η hε hε₁ hη hη₁
    let _ : NeZero p := ⟨by omega⟩
    obtain ⟨evaluate, hcircuit, hcount, hprob⟩ :=
      norm_of_exteriorDecay hD hp (by decide : 1 ≤ 1) hC hc hε hε₁ hη hη₁ hlocal
    have hN : (1 : ℝ) ≤ (L * L : ℕ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < L) (by omega)
    have hx : 1 ≤ ((L * L : ℕ) : ℝ) / (ε * η) := by
      apply (le_div_iff₀ (mul_pos hε hη)).2
      have hsmall : ε * η ≤ 1 := by simpa using mul_le_mul hε₁.le hη₁.le hη.le (zero_le_one : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using hsmall.trans hN
    refine ⟨evaluate, hcircuit, fun T ↦ (hcount T).trans (uniformNormCostBound_le_fullFrontier _ _ _ _ _ _ hx), ?_⟩
    let μ := gaussianGraphLaw G D p
    have hsame : {x | |(evaluate (gaussianGraphRows x)).run.1 / graphSquaredNorm (gaussianGraphRows x) - 1| > ε}
        =ᵐ[μ] {x | |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
            ε * graphSquaredNorm (gaussianGraphRows x)} := by
      filter_upwards [gaussianGraph_squaredNorm_ae_pos (L := L) (D := D) (p := p) (by omega) (by omega)] with x hx
      let Z := graphSquaredNorm (gaussianGraphRows x)
      let estimate := (evaluate (gaussianGraphRows x)).run.1
      have hZ : 0 < Z := hx
      change (ε < |estimate / Z - 1|) = (ε * Z < |estimate - Z|)
      rw [div_sub_one hZ.ne', abs_div, abs_of_pos hZ, lt_div_iff₀ hZ]
    rw [measureReal_congr hsame]
    exact hprob

end PEPSProofs.FrontierFive

import PEPSProofs.FixedObservableUniform

/-! A common logarithmic radius for projected and unprojected fixed-support readouts. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive

noncomputable def fiveFixedReadoutConstant (p m : ℕ) : ℝ :=
  fixedReadoutConstant 5 p m (2 * (6 : ℝ) ^ (2 * m))

theorem fiveFixedReadoutConstant_pos (p m : ℕ) : 0 < fiveFixedReadoutConstant p m :=
  fixedReadoutConstant_pos 5 p m (by positivity)

noncomputable def fiveFixedReadoutRadius (N p m : ℕ) (ε η : ℝ) : ℕ :=
  prefixRadius N (2 * fiveFixedReadoutConstant p m) (2 * (1 / 400)) ε η

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : ℕ}

theorem fiveFixedExteriorDecay_of_localSectorBounds (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (m : ℕ) (hlocal : ∀ (S : Finset V) (w : V), w ∉ S →
      Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) S (insert w S))) :
    FixedExteriorDecay G 5 p m (2 * (6 : ℝ) ^ (2 * m)) (1 / 100) := by
  intro X U w hm _ hwu _ t hfar
  let c := exteriorCut G X
  let order := (Fintype.equivFin c.selected).symm
  have h := exteriorDistance_single_of_localSectorBounds hp hdegree X hm order U w t hfar (hlocal U w hwu)
  have heq (x : gaussianGraphSamples G 5 p) :
      c.gaussianCutStateDistance U (insert w U) x = c.exteriorDistance order U (insert w U) x :=
    (c.gaussianCutStateDistance_symm U (insert w U) x).trans (exteriorDistance_eq_full X order U (insert w U) x).symm
  change (∫ x, c.gaussianCutStateDistance U (insert w U) x ∂gaussianGraphLaw G 5 p) ≤
    2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(1 / 100 : ℝ) * (t : ℝ))
  rw [integral_congr_ae (ae_of_all _ heq), show -(1 / 100 : ℝ) * (t : ℝ) = -(t : ℝ) / 100 by ring]
  exact h

variable [NeZero p]

theorem Cut.gaussianCutFillReadout_restore_log_uniform (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (X : Finset V) {m n : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (cProj : Cut G) (φ : cProj.removed → Fin p → ℂ) (hsub : cProj.removed ⊆ X)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (U W : Finset V) (hU : Disjoint U X) (hW : Disjoint W X)
    (t : ℕ) (hfar : ∀ w ∈ W, ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (hlocal : ∀ (S : Finset V) (w : V), w ∈ W → w ∉ S →
      Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) S (insert w S))) :
    let c := exteriorCut G X
    let μ := gaussianGraphLaw G 5 p
    let err := fun x ↦ |Real.log (c.gaussianCutFillReadout cProj φ (U ∪ W) x) -
      Real.log (c.gaussianCutFillReadout cProj φ U x)|
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤
      (Fintype.card V : ℝ) * fiveFixedReadoutConstant p m * Real.exp (-(1 / 400 : ℝ) * t) := by
  intro c μ err
  obtain ⟨hint, hraw⟩ := gaussianCutFillReadout_restore_log hp hdegree X hm order cProj φ hsub hφ
    U W hU hW t hfar hlocal
  refine ⟨hint, hraw.trans ?_⟩
  let H := ∏ v ∈ X, cProj.projectedGaussianFreshHalfBound 5 p v
  let Q := 2 * (6 : ℝ) ^ (2 * m)
  have hH : 0 ≤ H := Finset.prod_nonneg (fun v _ ↦ cProj.projectedGaussianFreshHalfBound_nonneg 5 p v)
  have hH' := cProj.projectedGaussianFreshHalfBound_prod_le_five p hdegree X hm
  have hCap : (1 + H) ^ (3 / 4 : ℝ) ≤ (1 + fiveReadoutHalfBound p ^ m) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (add_le_add_right hH' 1) (by norm_num)
  have hWpow : (W.card : ℝ) ^ (1 / 4 : ℝ) ≤ Fintype.card V := by
    by_cases h : W.card = 0
    · simp [h]
    · have hWpos : (1 : ℝ) ≤ W.card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact (Real.rpow_le_self_of_one_le hWpos (by norm_num)).trans (by exact_mod_cast W.card_le_univ)
  have hsplit : ((W.card : ℝ) * (Q * Real.exp (-(t : ℝ) / 100))) ^ (1 / 4 : ℝ) =
      (W.card : ℝ) ^ (1 / 4 : ℝ) * (Q ^ (1 / 4 : ℝ) * Real.exp (-(1 / 400 : ℝ) * t)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by dsimp [Q]; positivity) (by positivity),
      ← Real.exp_mul]
    congr 3
    ring
  change 8 * (1 + H) ^ (3 / 4 : ℝ) * ((W.card : ℝ) * (Q * Real.exp (-(t : ℝ) / 100))) ^
      (1 / 4 : ℝ) ≤ _
  rw [hsplit]
  calc
    _ ≤ 8 * (1 + fiveReadoutHalfBound p ^ m) ^ (3 / 4 : ℝ) *
        ((Fintype.card V : ℝ) * (Q ^ (1 / 4 : ℝ) * Real.exp (-(1 / 400 : ℝ) * t))) := by
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      have hBase : 0 ≤ fiveReadoutHalfBound p := zero_le_one.trans (one_le_fiveReadoutHalfBound p)
      gcongr
    _ = _ := by unfold fiveFixedReadoutConstant fixedReadoutConstant fiveReadoutHalfBound; dsimp [Q]; ring

theorem gaussianFixedReadout_ratio_probability (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (hN : 0 < Fintype.card V) (X : Finset V) {m : ℕ} (hm : X.card ≤ m)
    (cNum cDen : Cut G) (φ : cNum.removed → Fin p → ℂ) (ψ : cDen.removed → Fin p → ℂ)
    (hNum : cNum.removed ⊆ X) (hDen : cDen.removed ⊆ X)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hψ : ∀ w, ∑ s, Complex.normSq (ψ w s) = 1)
    (B : ℕ → Finset V) (hB : ∀ r, X ⊆ B r)
    (hfar : ∀ r (w : V), w ∉ B r → ∀ x ∈ X, r + 1 ≤ G.dist w x)
    (hlocal : ∀ (S : Finset V) (w : V), w ∉ S →
      Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) S (insert w S)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let μ := gaussianGraphLaw G 5 p
    let r := fiveFixedReadoutRadius (Fintype.card V) p m ε η
    let c := exteriorCut G X
    let full := fun x ↦ c.gaussianCutFillReadout cNum φ (Finset.univ \ X) x /
      c.gaussianCutFillReadout cDen ψ (Finset.univ \ X) x
    let approx := fun x ↦ c.gaussianCutFillReadout cNum φ (B r \ X) x /
      c.gaussianCutFillReadout cDen ψ (B r \ X) x
    μ.real {x | |approx x - full x| > ε * full x} ≤ η := by
  have h := gaussianFixedReadout_ratio_probability_of_exteriorDecay hp (by decide : 5 ≠ 0)
    hdegree hN X hm (by positivity) (by norm_num : (0 : ℝ) < 1 / 100)
    (fiveFixedExteriorDecay_of_localSectorBounds hp hdegree m hlocal)
    cNum cDen φ ψ hNum hDen hφ hψ B hB hfar hε hη
  simpa only [fiveFixedReadoutRadius, fiveFixedReadoutConstant,
    show (1 / 100 : ℝ) / 4 = 1 / 400 by norm_num] using h

end PEPSProofs.FrontierFive

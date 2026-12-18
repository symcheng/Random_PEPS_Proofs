import PEPSProofs.FixedObservableConstants
import PEPSProofs.FixedObservableGaussian
import PEPSProofs.FixedObservableRadius

/-! Bounded-support log readouts from the same-draw exterior trace estimate,
at arbitrary physical and bond dimensions. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- A fixed exterior support is insensitive, in mean trace norm, to restoring
a single distant tensor. Both cut states use the same Gaussian sample. -/
def FixedExteriorDecay (G : SimpleGraph V) [DecidableRel G.Adj] (D p m : ℕ) (C β : ℝ) : Prop :=
  ∀ (X U : Finset V) (w : V), X.card ≤ m → Disjoint U X → w ∉ U → w ∉ X →
    ∀ t : ℕ, (∀ x ∈ X, t + 1 ≤ G.dist w x) →
      (∫ x, (exteriorCut G X).gaussianCutStateDistance U (insert w U) x ∂gaussianGraphLaw G D p) ≤
        C * Real.exp (-β * (t : ℝ))

theorem FixedExteriorDecay.mono {m n : ℕ} {C β : ℝ} (hm : m ≤ n)
    (h : FixedExteriorDecay G D p n C β) : FixedExteriorDecay G D p m C β :=
  fun X U w hX ↦ h X U w (hX.trans hm)

theorem Cut.gaussianCutStateDistance_triangle (c : Cut G) (U W T : Finset V)
    (x : gaussianGraphSamples G D p) :
    c.gaussianCutStateDistance U T x ≤
      c.gaussianCutStateDistance U W x + c.gaussianCutStateDistance W T x := by
  let R := fun S ↦ c.cutState (gaussianGraphRows x) S
  change Matrix.rectangularTraceNorm (R U - R T) ≤
    Matrix.rectangularTraceNorm (R U - R W) + Matrix.rectangularTraceNorm (R W - R T)
  rw [show R U - R T = (R U - R W) + (R W - R T) by abel]
  exact Matrix.rectangularTraceNorm_add_le _ _

theorem Cut.gaussianCutStateDistance_symm (c : Cut G) (U W : Finset V)
    (x : gaussianGraphSamples G D p) :
    c.gaussianCutStateDistance U W x = c.gaussianCutStateDistance W U x := by
  let R := fun S ↦ c.cutState (gaussianGraphRows x) S
  change Matrix.rectangularTraceNorm (R U - R W) = Matrix.rectangularTraceNorm (R W - R U)
  rw [show R U - R W = (-1 : ℂ) • (R W - R U) by simp,
    Matrix.rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]

/-- Sum the trace-distance bounds along the actual sequence of restorations. -/
theorem Cut.gaussianCutStateDistance_restore (c : Cut G) (U W : Finset V)
    (hU : Disjoint U c.removed) (hW : Disjoint W c.removed) (b : ℝ) (hb : 0 ≤ b)
    (hstep : ∀ S w, Disjoint S c.removed → w ∈ W → w ∉ S →
      (∫ x, c.gaussianCutStateDistance S (insert w S) x ∂gaussianGraphLaw G D p) ≤ b) :
    (∫ x, c.gaussianCutStateDistance U (U ∪ W) x ∂gaussianGraphLaw G D p) ≤ W.card * b := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [gaussianCutStateDistance]
  | @insert w W hw ih =>
    have hW' : Disjoint W c.removed := hW.mono_left (Finset.subset_insert w W)
    have hprev := ih hW' (fun S v hvS hvW ↦ hstep S v hvS (Finset.mem_insert_of_mem hvW))
    have hchange : (∫ x, c.gaussianCutStateDistance (U ∪ W) (insert w (U ∪ W)) x
        ∂gaussianGraphLaw G D p) ≤ b := by
      by_cases hmem : w ∈ U ∪ W
      · simpa [Finset.insert_eq_of_mem hmem, gaussianCutStateDistance] using hb
      · exact hstep _ _ (Finset.disjoint_union_left.mpr ⟨hU, hW'⟩) (Finset.mem_insert_self _ _) hmem
    rw [Finset.union_insert, Finset.card_insert_of_notMem hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h₁ := c.integrable_gaussianCutStateDistance (D := D) (p := p) U (U ∪ W)
    have h₂ := c.integrable_gaussianCutStateDistance (D := D) (p := p) (U ∪ W) (insert w (U ∪ W))
    have h₃ := c.integrable_gaussianCutStateDistance (D := D) (p := p) U (insert w (U ∪ W))
    refine (integral_mono h₃ (h₁.add h₂) (c.gaussianCutStateDistance_triangle _ _ _)).trans ?_
    change (∫ x, c.gaussianCutStateDistance U (U ∪ W) x +
      c.gaussianCutStateDistance (U ∪ W) (insert w (U ∪ W)) x ∂gaussianGraphLaw G D p) ≤ _
    rw [integral_add h₁ h₂]
    exact add_le_add hprev hchange

noncomputable def fixedReadoutConstant (D p m : ℕ) (C : ℝ) : ℝ :=
  8 * (1 + Cut.readoutHalfBound D p ^ m) ^ (3 / 4 : ℝ) * C ^ (1 / 4 : ℝ)

theorem fixedReadoutConstant_pos (D p m : ℕ) {C : ℝ} (hC : 0 < C) :
    0 < fixedReadoutConstant D p m C := by
  have h := (zero_lt_one : (0 : ℝ) < 1).trans_le (Cut.one_le_readoutHalfBound D p)
  unfold fixedReadoutConstant
  positivity

variable [NeZero p]

theorem gaussianCutFillReadout_restore_log_of_exteriorDecay (hp : 1 < p) (hD : D ≠ 0)
    (hdegree : ∀ v, G.degree v = 4) {m : ℕ} {C β : ℝ} (hC : 0 < C)
    (hlocal : FixedExteriorDecay G D p m C β)
    (X : Finset V) (hm : X.card ≤ m) (cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hsub : cProj.removed ⊆ X) (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1)
    (U W : Finset V) (hU : Disjoint U X) (hW : Disjoint W X)
    (t : ℕ) (hfar : ∀ w ∈ W, ∀ v ∈ X, t + 1 ≤ G.dist w v) :
    let c := exteriorCut G X
    let μ := gaussianGraphLaw G D p
    let err := fun x ↦ |Real.log (c.gaussianCutFillReadout cProj φ U x) -
      Real.log (c.gaussianCutFillReadout cProj φ (U ∪ W) x)|
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤
      (Fintype.card V : ℝ) * fixedReadoutConstant D p m C * Real.exp (-(β / 4) * t) := by
  intro c μ err
  have hUW : Disjoint (U ∪ W) X := Finset.disjoint_union_left.mpr ⟨hU, hW⟩
  let b := C * Real.exp (-β * (t : ℝ))
  have hb : 0 ≤ b := mul_nonneg hC.le (Real.exp_nonneg _)
  have hdist := c.gaussianCutStateDistance_restore U W hU hW b hb
    (fun S w hS hwW hwS ↦ hlocal X S w hm hS hwS
      (fun hwX ↦ Finset.disjoint_left.mp hW hwW hwX) t (hfar w hwW))
  obtain ⟨hint, hmean⟩ := c.gaussianCutFillReadout_log_bound cProj φ hsub hφ hp hD U (U ∪ W) hU hUW
  refine ⟨hint, hmean.trans ?_⟩
  let H := ∏ v ∈ X, cProj.projectedGaussianFreshHalfBound D p v
  have hH : 0 ≤ H := Finset.prod_nonneg (fun v _ ↦ cProj.projectedGaussianFreshHalfBound_nonneg D p v)
  have hH' := cProj.projectedGaussianFreshHalfBound_prod_le D p hdegree X hm
  have hBase : 0 ≤ Cut.readoutHalfBound D p := zero_le_one.trans (Cut.one_le_readoutHalfBound D p)
  have hCap : (1 + H) ^ (3 / 4 : ℝ) ≤ (1 + Cut.readoutHalfBound D p ^ m) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (add_le_add_right hH' 1) (by norm_num)
  have hWpow : (W.card : ℝ) ^ (1 / 4 : ℝ) ≤ Fintype.card V := by
    by_cases h : W.card = 0
    · simp [h]
    · have hf : (1 : ℝ) ≤ W.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact (Real.rpow_le_self_of_one_le hf (by norm_num)).trans (by exact_mod_cast W.card_le_univ)
  have hsplit : ((W.card : ℝ) * b) ^ (1 / 4 : ℝ) =
      (W.card : ℝ) ^ (1 / 4 : ℝ) * (C ^ (1 / 4 : ℝ) * Real.exp (-(β / 4) * t)) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity), ← Real.exp_mul]
    congr 3
    ring
  have hnonneg : 0 ≤ ∫ x, c.gaussianCutStateDistance (D := D) (p := p) U (U ∪ W) x ∂μ :=
    integral_nonneg (fun _ ↦ Matrix.rectangularTraceNorm_nonneg _)
  calc
    _ ≤ 8 * (1 + H) ^ (3 / 4 : ℝ) * ((W.card : ℝ) * b) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hdist (by norm_num)) (by positivity)
    _ ≤ 8 * (1 + Cut.readoutHalfBound D p ^ m) ^ (3 / 4 : ℝ) *
        ((Fintype.card V : ℝ) * (C ^ (1 / 4 : ℝ) * Real.exp (-(β / 4) * t))) := by
      rw [hsplit]
      gcongr
    _ = _ := by unfold fixedReadoutConstant; ring

theorem gaussianFixedReadout_ratio_probability_of_exteriorDecay (hp : 1 < p) (hD : D ≠ 0) (hdegree : ∀ u, G.degree u = 4)
    (hN : 0 < Fintype.card V) (X : Finset V) {m : ℕ} (hm : X.card ≤ m)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) (hlocal : FixedExteriorDecay G D p m C β)
    (cNum cDen : Cut G) (φ : cNum.removed → Fin p → ℂ) (ψ : cDen.removed → Fin p → ℂ)
    (hNum : cNum.removed ⊆ X) (hDen : cDen.removed ⊆ X)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hψ : ∀ w, ∑ s, Complex.normSq (ψ w s) = 1)
    (B : ℕ → Finset V) (hB : ∀ r, X ⊆ B r)
    (hfar : ∀ r (w : V), w ∉ B r → ∀ x ∈ X, r + 1 ≤ G.dist w x)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let μ := gaussianGraphLaw G D p
    let r := prefixRadius (Fintype.card V) (2 * fixedReadoutConstant D p m C) (2 * (β / 4)) ε η
    let c := exteriorCut G X
    let full := fun x ↦ c.gaussianCutFillReadout cNum φ (Finset.univ \ X) x /
      c.gaussianCutFillReadout cDen ψ (Finset.univ \ X) x
    let approx := fun x ↦ c.gaussianCutFillReadout cNum φ (B r \ X) x /
      c.gaussianCutFillReadout cDen ψ (B r \ X) x
    μ.real {x | |approx x - full x| > ε * full x} ≤ η := by
  classical
  intro μ r c full approx
  let MF := Finset.univ \ X
  let T (n : ℕ) := B n \ X
  let W (n : ℕ) := Finset.univ \ B n
  have hT (n : ℕ) : Disjoint (T n) X := Finset.sdiff_disjoint
  have hW (n : ℕ) : Disjoint (W n) X :=
    Disjoint.mono_right (hB n) Finset.sdiff_disjoint
  have hMF : Disjoint MF X := Finset.sdiff_disjoint
  have hUnion (n : ℕ) : T n ∪ W n = MF := by
    ext v
    simp only [T, W, MF, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have h : v ∈ X → v ∈ B n := fun hv ↦ hB n hv
    tauto
  have hpos (d : Cut G) (χ : d.removed → Fin p → ℂ) (hd : d.removed ⊆ X)
      (hχ : ∀ w, ∑ s, Complex.normSq (χ w s) = 1) (U : Finset V) (hU : Disjoint U X) :
      ∀ᵐ x ∂μ, 0 < c.gaussianCutFillReadout d χ U x :=
    (c.gaussianCutFillReadout_inverse_half d χ hd hχ hp hD U hU).1
  have hrestore (d : Cut G) (χ : d.removed → Fin p → ℂ) (hd : d.removed ⊆ X)
      (hχ : ∀ w, ∑ s, Complex.normSq (χ w s) = 1) (n : ℕ) :
      let err := fun x ↦ |Real.log (c.gaussianCutFillReadout d χ (T n) x) -
        Real.log (c.gaussianCutFillReadout d χ MF x)|
      Integrable err μ ∧ (∫ x, err x ∂μ) ≤
        (Fintype.card V : ℝ) * fixedReadoutConstant D p m C * Real.exp (-(β / 4) * n) := by
    simpa only [hUnion n] using
      (gaussianCutFillReadout_restore_log_of_exteriorDecay hp hD hdegree hC hlocal X hm d χ hd hχ
        (T n) (W n) (hT n) (hW n) n (fun w hw ↦ hfar n w (Finset.mem_sdiff.mp hw).2))
  apply fixedSupportRatio_at_radius hN (c.gaussianCutFillReadout cNum φ MF)
    (c.gaussianCutFillReadout cDen ψ MF) (fun n ↦ c.gaussianCutFillReadout cNum φ (T n))
    (fun n ↦ c.gaussianCutFillReadout cDen ψ (T n))
    (mul_pos (by norm_num : (0 : ℝ) < 2) (fixedReadoutConstant_pos D p m hC))
    (by positivity : (0 : ℝ) < β / 4) hε hη
    (c.measurable_gaussianCutFillReadout cNum φ MF) (c.measurable_gaussianCutFillReadout cDen ψ MF)
    (fun n ↦ c.measurable_gaussianCutFillReadout cNum φ (T n))
    (fun n ↦ c.measurable_gaussianCutFillReadout cDen ψ (T n))
  · intro n
    filter_upwards [hpos cNum φ hNum hφ MF hMF, hpos cDen ψ hDen hψ MF hMF,
      hpos cNum φ hNum hφ (T n) (hT n), hpos cDen ψ hDen hψ (T n) (hT n)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · exact fun n ↦ (hrestore cNum φ hNum hφ n).1
  · exact fun n ↦ (hrestore cDen ψ hDen hψ n).1
  · intro n
    refine (add_le_add (hrestore cNum φ hNum hφ n).2 (hrestore cDen ψ hDen hψ n).2).trans_eq ?_
    ring

end PEPSProofs.FrontierFive

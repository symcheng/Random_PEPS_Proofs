import PEPSProofs.BornTiltDeletionRecursion
import PEPSProofs.BornTiltFreshReadout

/-! Turn the single-site Gamma estimates into bounds for actual Gaussian
network deletions. All three readouts use the same fresh sample and the
same relabeling of its closed virtual legs. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ComplexOrder ENNReal Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private def bornClosedRegister (v : V) (S : Finset (IncidentEdge G v)) : ClosedConfig S D ≃ Fin (D ^ S.card) :=
  (Fintype.equivFin _).trans (finCongr (by simp [ClosedConfig]))

/-- Put the selected closed virtual labels before the open labels. -/
def bornClosedIndexEquiv (v : V) (S : Finset (IncidentEdge G v)) :
    SiteIndex G D v ≃ Fin (D ^ S.card) × OpenConfig S D :=
  (closedOpenConfig S D).trans ((bornClosedRegister v S).prodCongr (Equiv.refl _))

/-- This coordinate map is independent of the cavity and of the history. -/
def bornClosedSampleEquiv (v : V) (S : Finset (IncidentEdge G v)) :
    (Fin p × Fin (Fintype.card (SiteIndex G D v))) ≃ Fin p × (Fin (D ^ S.card) × OpenConfig S D) :=
  (Equiv.refl (Fin p)).prodCongr ((Fintype.equivFin (SiteIndex G D v)).symm.trans (bornClosedIndexEquiv v S))

private theorem bornCommonCavity_submatrix [NeZero p] (hD : D ≠ 0)
    (A : SiteRows G D p) (U : Finset V) (v : V) (S : Finset (IncidentEdge G v))
    (hS : BornCommonClosed v U S) (ht : (cavityState (activityOperators A U) v).trace = 1) :
    ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      (cavityState (activityOperators A U) v).submatrix
        (bornClosedIndexEquiv v S).symm (bornClosedIndexEquiv v S).symm = closedDensity τ (D ^ S.card) := by
  classical
  have hInactive (e : IncidentEdge G v) (he : e ∈ S) :
      ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ activityOperators A U w = 1 := by
    obtain ⟨w, hne, hw, f, hf⟩ := hS e he
    exact ⟨w, hne, f, hf, by simp [activityOperators, hw]⟩
  obtain ⟨τ, hτ, htτ, hsplit⟩ := cavityState_closed_submatrix (activityOperators A U) v S hInactive
    (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hD⟩) hD (activity_cavityState_posSemidef A U v) ht
  refine ⟨τ, hτ, htτ, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  let e : ClosedConfig S D ≃ Fin (D ^ S.card) := bornClosedRegister v S
  have h := congrArg (fun A : Matrix _ _ ℂ ↦ A (e.symm i, j) (e.symm k, l)) hsplit
  simpa [bornClosedIndexEquiv, e, closedDensity, Matrix.kronecker_apply, Matrix.one_apply,
    e.symm.injective.eq_iff] using h

private theorem bornDefectInsertion_closedProbe [NeZero p] (hD : D ≠ 0)
    (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) (r : gaussianGraphOutsideSamples G D p v)
    (ht : (cavityState (activityOperators
      (bornDefectRows (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) H y) U) v).trace = 1) :
    ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      ∀ a : gaussianGraphSiteSample G D p v,
        let A := bornDefectRows (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) H y
        partialContraction A (insert v U) / partialContraction A U =
          bornClosedSiteProbe τ (bornSiteProfile H y v) (reindexSample (bornClosedSampleEquiv v S) a) := by
  obtain ⟨τ, hτ, htτ, he⟩ := bornCommonCavity_submatrix hD _ U v S hS ht
  refine ⟨τ, hτ, htτ, fun a ↦ ?_⟩
  have h := bornDefectInsertion_split_fresh hD H y U v hv (bornClosedIndexEquiv v S) r a
  dsimp only at h ⊢
  rw [h, he]
  change bornSiteProbe _ (bornSiteProfile H y v) (reindexSample (bornClosedSampleEquiv v S) a) = _
  cases bornSiteProfile H y v <;> rfl

theorem bornDefectInsertion_closedProbe_ae [NeZero p] (hD : D ≠ 0)
    (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
        ∀ a : gaussianGraphSiteSample G D p v,
          let A := bornDefectRows (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) H y
          partialContraction A (insert v U) / partialContraction A U =
            bornClosedSiteProbe τ (bornSiteProfile H y v) (reindexSample (bornClosedSampleEquiv v S) a) :=
  (bornDefectCavity_trace_one_ae_outside hD (NeZero.ne p) H y U v hv).mono fun r ht ↦
    bornDefectInsertion_closedProbe hD H y U v hv S hS r ht

omit [Fintype V] in
private theorem bornDefectRows_empty (A : SiteRows G D p) (y : (∅ : Finset V) → Fin p) :
    bornDefectRows A ∅ y = A := by
  funext v s
  simp [bornDefectRows]

theorem bornBaselineInsertion_closedProbe_ae [NeZero p] (hD : D ≠ 0)
    (U : Finset V) (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
        ∀ a : gaussianGraphSiteSample G D p v,
          let A := gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))
          partialContraction A (insert v U) / partialContraction A U =
            bornClosedSiteProbe τ (none : Option (Fin p → ℂ)) (reindexSample (bornClosedSampleEquiv v S) a) := by
  simpa only [bornDefectRows_empty, bornSiteProfile, Finset.notMem_empty, dite_false] using
    bornDefectInsertion_closedProbe_ae hD (∅ : Finset V) (fun _ ↦ (0 : Fin p)) U v hv S hS

/-- The cost for the tilt ratio alone, when the target mask skips this vertex. -/
def bornTiltTwoFactorCost (d : ℕ) (φ₀ : Option (Fin p → ℂ)) (l b g : ℝ) : ℝ≥0∞ :=
  bornGammaMeanMoment (bornClosedSiteShape d φ₀) (l * b) ^ b⁻¹ *
    bornGammaMeanMoment (p * d : ℕ) (-(l * g)) ^ g⁻¹

/-- The cost when the tilt and target ratio both use the fresh vertex. -/
def bornTiltThreeFactorCost (d : ℕ) (φ₁ φ₀ : Option (Fin p → ℂ)) (q l a b g : ℝ) : ℝ≥0∞ :=
  bornGammaMeanMoment (bornClosedSiteShape d φ₁) (-(q * a)) ^ a⁻¹ * bornTiltTwoFactorCost d φ₀ l b g

omit [Fintype V] in
private theorem inter_insert_target_of_mem (X U : Finset V) {v : V} (hv : v ∈ X) :
    X ∩ insert v U = insert v (X ∩ U) := by
  ext w
  by_cases h : w = v
  · subst w
    simp [hv]
  · simp [h]

omit [Fintype V] in
private theorem inter_insert_target_of_not_mem (X U : Finset V) {v : V} (hv : v ∉ X) :
    X ∩ insert v U = X ∩ U := by
  ext w
  by_cases h : w = v
  · subst w
    simp [hv]
  · simp [h]

private theorem none_unit (φ : Fin p → ℂ) (h : none = some φ) : ∑ j, Complex.normSq (φ j) = 1 := by cases h

/-- Reindex a fresh site once for all three readouts. At a site skipped by
the target, only its exponent changes. This equality is independent of the
choice of moment inequality used afterwards. -/
theorem bornTiltDeletionStep_closed_ae (hD : D ≠ 0) (hp : p ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) (q l : ℝ) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      ∃ T B Z : Matrix (OpenConfig S D) (OpenConfig S D) ℂ,
        T.PosSemidef ∧ T.trace = 1 ∧ B.PosSemidef ∧ B.trace = 1 ∧ Z.PosSemidef ∧ Z.trace = 1 ∧
        (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U q l
          ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) =
        ∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe T (bornSiteProfile K a v) x ^ (-(if v ∈ X then q else 0)) *
          (bornClosedSiteProbe B (bornSiteProfile H y v) x / bornClosedSiteProbe Z none x) ^ l)
          ∂law (Fin p × (Fin (D ^ S.card) × OpenConfig S D)) := by
  classical
  let _ : NeZero p := ⟨hp⟩
  have hS₁ : BornCommonClosed v (X ∩ U) S := by
    intro e he
    obtain ⟨w, hn, hw, f, hf⟩ := hS e he
    exact ⟨w, hn, fun h ↦ hw (Finset.mem_inter.mp h).2, f, hf⟩
  have hvU : v ∉ X ∩ U := fun h ↦ hv (Finset.mem_inter.mp h).2
  filter_upwards [bornDefectContraction_ae_pos_outside hD hp K a (X ∩ U) v hvU,
    bornDefectInsertion_closedProbe_ae hD K a (X ∩ U) v hvU S hS₁,
    bornDefectInsertion_closedProbe_ae hD H y U v hv S hS,
    bornBaselineInsertion_closedProbe_ae hD U v hv S hS] with r hpos hτ₁ hτ₀ hτ
  obtain ⟨τ₁, hτ₁, ht₁, hread₁⟩ := hτ₁
  obtain ⟨τ₀, hτ₀, ht₀, hread₀⟩ := hτ₀
  obtain ⟨τ, hτ, ht, hread⟩ := hτ
  refine ⟨τ₁, τ₀, τ, hτ₁, ht₁, hτ₀, ht₀, hτ, ht, ?_⟩
  let d := D ^ S.card
  let φ₁ := bornSiteProfile K a v
  let φ₀ := bornSiteProfile H y v
  let R₁ := bornClosedSiteProbe τ₁ φ₁ (d := d)
  let R₀ := bornClosedSiteProbe τ₀ φ₀ (d := d)
  let R := bornClosedSiteProbe τ (none : Option (Fin p → ℂ)) (d := d)
  let k (z : Sample (Fin p × (Fin d × OpenConfig S D))) := ENNReal.ofReal (R₁ z ^ (-(if v ∈ X then q else 0)) * (R₀ z / R z) ^ l)
  have hk : Measurable k := (((bornClosedSiteProbe_measurable τ₁ φ₁ (bornSiteProfile_unit K a v)).pow_const _).mul
    (((bornClosedSiteProbe_measurable τ₀ φ₀ (bornSiteProfile_unit H y v)).div
      (bornClosedSiteProbe_measurable τ none none_unit)).pow_const _)).ennreal_ofReal
  have hLift := (reindexSample_measurePreserving (bornClosedSampleEquiv (D := D) (p := p) v S)).lintegral_comp hk
  have hEval (f : gaussianGraphSiteSample G D p v) :
      bornTiltDeletionWeight H K y a X (insert v U) U q l ((gaussianGraphSplit G D p v).symm (r, f)) =
      k (reindexSample (bornClosedSampleEquiv v S) f) := by
    dsimp only [bornTiltDeletionWeight, k, R₁, R₀, R, φ₁, φ₀, d]
    by_cases hvX : v ∈ X
    · rw [ite_eq_left hvX, inter_insert_target_of_mem X U hvX, hread₁ f, hread₀ f, hread f]
    let σ := gaussianGraphSplit G D p v
    let A := bornDefectRows (gaussianGraphRows (σ.symm (r, f))) K a
    have hNZ : partialContraction A (X ∩ U) ≠ 0 := by
      unfold partialContraction
      rw [show activityOperators A (X ∩ U) = _ from bornDefectActivity_split_fresh K a (X ∩ U) v hvU r f]
      exact hpos.ne'
    rw [ite_eq_right hvX, neg_zero, Real.rpow_zero, inter_insert_target_of_not_mem X U hvX,
      div_self hNZ, Real.one_rpow, hread₀ f, hread f]
  simp_rw [hEval]
  exact hLift

/-- Actual conditional moment when the target mask includes the deleted
vertex. The two sharp modes may be different and may use different labels. -/
theorem bornTiltDeletionStep_threeFactor_ae (hD : D ≠ 0) (hp : p ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (hvX : v ∈ X) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    {q l a₁ b g : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (ha : 0 < a₁) (hb : 0 < b) (hg : 0 < g)
    (habg : a₁⁻¹ + b⁻¹ + g⁻¹ = 1) (hlb : 1 ≤ l * b)
    (h₁ : q * a₁ < (bornClosedSiteShape (D ^ S.card) (bornSiteProfile K a v) : ℝ))
    (hR : l * g < ((p * D ^ S.card : ℕ) : ℝ)) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U q l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      bornTiltThreeFactorCost (D ^ S.card) (bornSiteProfile K a v) (bornSiteProfile H y v) q l a₁ b g := by
  classical
  let _ : NeZero p := ⟨hp⟩
  filter_upwards [bornTiltDeletionStep_closed_ae hD hp H K y a X U v hv S hS q l]
    with r ⟨T, B, Z, hT, ht, hB, hb', hZ, hz, he⟩
  rw [he, ite_eq_left hvX]
  simpa only [bornTiltThreeFactorCost, bornTiltTwoFactorCost, mul_assoc] using
    bornClosedSite_threeFactor_lintegral_le_gamma (pow_pos (Nat.pos_of_ne_zero hD) S.card)
      T B Z hT ht hB hb' hZ hz _ _ (bornSiteProfile_unit K a v) (bornSiteProfile_unit H y v)
      hq hl ha hb hg habg hlb h₁ hR

/-- Actual conditional moment when the target mask skips the deleted
vertex. This includes the first deletion, at which `S` may be empty. -/
theorem bornTiltDeletionStep_twoFactor_ae (hD : D ≠ 0) (hp : p ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (hvX : v ∉ X) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    (q : ℝ) {l b g : ℝ} (hl : 0 ≤ l) (hb : 0 < b) (hg : 0 < g) (hbg : b⁻¹ + g⁻¹ = 1)
    (hlb : 1 ≤ l * b) (hR : l * g < ((p * D ^ S.card : ℕ) : ℝ)) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U q l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      bornTiltTwoFactorCost (D ^ S.card) (bornSiteProfile H y v) l b g := by
  classical
  let _ : NeZero p := ⟨hp⟩
  filter_upwards [bornTiltDeletionStep_closed_ae hD hp H K y a X U v hv S hS q l]
    with r ⟨_, B, Z, _, _, hB, ht, hZ, hz, he⟩
  rw [he, ite_eq_right hvX]
  simp only [neg_zero, Real.rpow_zero, one_mul]
  exact bornClosedSite_twoFactor_lintegral_le_gamma (pow_pos (Nat.pos_of_ne_zero hD) S.card)
    B Z hB ht hZ hz _ (bornSiteProfile_unit H y v) hl hb hg hbg hlb hR

end PEPSProofs.ReadoutBorn

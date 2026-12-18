import PEPSProofs.ReadoutDeletionNearHalfSingletonCut
import PEPSProofs.ReadoutDeletionNearHalfSingletonCharge
import PEPSProofs.ReadoutDeletionEightDimerTariff
import PEPSProofs.ReadoutDeletionEightDimerGaussianRegisters

/-! With one endpoint inactive, a two-site cut uses the singleton
charge on the active endpoint. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

set_option maxHeartbeats 1400000 in
/-- The singleton charge on the original pair cut, including the unused
Gaussian draw at its inactive endpoint. -/
theorem readoutCut_dimer_one_active_moment {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (T : Finset V) (v w : V)
    (hv : v ∉ T) (hw : w ∉ T) (htr : h v = none)
    (S : Finset (IncidentEdge G v)) (hd : 3 < 2 * D ^ S.card)
    (hS : ∀ e ∈ S, ∃ u, v ≠ u ∧ u ∉ T ∧ ∃ f : IncidentEdge G u, e.val = f.val) :
    ReadoutCutRatioMoment (G := G) (D := D) {v, w} q h (insert v T) T (8 / 3)
      ((ENNReal.ofReal (readoutGammaSecond (2 * D ^ S.card : ℕ))) ^ (1 / 3 : ℝ) *
        (ENNReal.ofReal (readoutGammaThird (2 * D ^ S.card : ℕ))) ^ (2 / 3 : ℝ)) := by
  classical
  let C : Finset V := {v, w}
  let U := insert v T
  let e := readoutCutIso G D C
  let μ := readoutCutInsideLaw G D C
  let ν := readoutCutOutsideLaw G D C
  let f := deletionContraction (G := G) (D := D) q h T
  let s : C := ⟨v, by simp [C]⟩
  let eval (x : ReadoutCutInside G D C) := x s
  have hEval : MeasurePreserving eval μ (gaussianGraphSiteLaw G D 2 v) := by
    let _ : Fintype C := Subtype.fintype _
    exact measurePreserving_eval (fun u : C ↦ gaussianGraphSiteLaw G D 2 u.val) s
  have hm : Measurable (fun z ↦ f (e.symm z)) := (deletionContraction_measurable _ _ _).comp e.symm.measurable
  have hAe : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) := by
    have hGlobal := (gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD).mono (fun x hx ↦ hx h T)
    exact ((readoutCutIso_measurePreserving (G := G) D C).symm e).quasiMeasurePreserving.ae hGlobal
  have hExt : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 < f (e.symm (x, y)) :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun x y ↦ 0 < f (e.symm (x, y)))
      (measurableSet_lt measurable_const hm)).mp (Measure.ae_ae_of_ae_prod hAe)
  unfold ReadoutCutRatioMoment
  filter_upwards [hExt] with y hy
  change ∀ᵐ x ∂μ, 0 < f (e.symm (x, y)) at hy
  obtain ⟨x₀, hx₀⟩ := hy.exists
  let z₀ := e.symm (x₀, y)
  let b : gaussianGraphOutsideSamples G D 2 v := fun t ↦ z₀ t.val
  let d (a : gaussianGraphSiteSample G D 2 v) := (gaussianGraphSplit G D 2 v).symm (b, a)
  have hdv (a : gaussianGraphSiteSample G D 2 v) : d a v = a :=
    splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 2) v (b, a)
  have hdext (a : gaussianGraphSiteSample G D 2 v) (t : V) (ht : t ≠ v) : d a t = z₀ t :=
    splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (b, a) ⟨t, ht⟩
  have hUn (t : V) (ht : t ∈ T) : t ∉ C := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hv ht
    · exact hw ht
  have hDen : 0 < f (d 0) := by
    have heq : f (d 0) = f z₀ := deletionContraction_congr q h T
      (fun t ht ↦ hdext 0 t (fun he ↦ hv (he ▸ ht)))
    rw [heq]
    exact hx₀
  have hB := (gaussianGraph_traced_cavity_second_and_core hq.le hq₁.le hD h T v hv htr S hd hS b hDen.ne').2
  let F (a : gaussianGraphSiteSample G D 2 v) :=
    ENNReal.ofReal ((deletionContraction q h U (d a) / f (d a)) ^ (-(8 / 3) : ℝ))
  have hEq (x : ReadoutCutInside G D C) (t : V) (ht : t ∈ U) :
      e.symm (x, y) t = d (eval x) t := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (readoutCutIso_symm_inside C x y s).trans (hdv _).symm
    · have houtside := (readoutCutIso_symm_outside C x y ⟨t, hUn t ht⟩).trans
        (readoutCutIso_symm_outside C x₀ y ⟨t, hUn t ht⟩).symm
      exact houtside.trans (hdext _ _ (fun he ↦ hv (he ▸ ht))).symm
  have hTest (x : ReadoutCutInside G D C) :
      deletionForwardRatio q h U T (e.symm (x, y)) ^ (8 / 3 : ℝ) = F (eval x) := by
    have hU := deletionContraction_congr q h U (hEq x)
    have hT := deletionContraction_congr q h T (fun t ht ↦ hEq x t (Finset.mem_insert_of_mem ht))
    have hNu : 0 ≤ deletionContraction q h U (d (eval x)) := contraction_nonneg _ hq.le hq₁.le _ _
    have hNt : 0 ≤ deletionContraction q h T (d (eval x)) := contraction_nonneg _ hq.le hq₁.le _ _
    rw [deletionForwardRatio, hU, hT, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hNt hNu) (by norm_num)]
    unfold F f
    rw [Real.rpow_neg (div_nonneg hNu hNt), ← Real.inv_rpow (div_nonneg hNu hNt), inv_div]
  have hdM : Measurable d := (gaussianGraphSplit G D 2 v).symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hFM : Measurable F :=
    ((((deletionContraction_measurable q h U).comp hdM).div
      ((deletionContraction_measurable q h T).comp hdM)).pow_const _).ennreal_ofReal
  change (∫⁻ x, deletionForwardRatio q h U T (e.symm (x, y)) ^ (8 / 3 : ℝ) ∂μ) ≤ _
  simp_rw [hTest]
  rw [hEval.lintegral_comp hFM]
  exact hB

/-- No active site in the block gives a conditional cost at most one. -/
theorem readoutCut_inactive_block_moment (C U : Finset V) (hCU : Disjoint U C)
    (q : ℝ) (h : V → Option (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) r 1 := by
  have hs : U \ C = U := Finset.sdiff_eq_self_of_disjoint hCU
  unfold ReadoutCutRatioMoment
  refine ae_of_all _ fun y ↦ ?_
  calc
    _ ≤ ∫⁻ _ : ReadoutCutInside G D C, 1 ∂readoutCutInsideLaw G D C := by
      apply lintegral_mono
      intro x
      rw [hs, ← ENNReal.one_rpow r]
      apply ENNReal.rpow_le_rpow _ hr
      exact ENNReal.ofReal_le_one.mpr (div_self_le_one _)
    _ = 1 := by simp

private theorem oneActive_dimer_gamma_tariff (hD : 6 ≤ D)
    {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ((ENNReal.ofReal (readoutGammaSecond (2 * D ^ (i + 1) : ℕ))) ^ (1 / 3 : ℝ) *
      (ENNReal.ofReal (readoutGammaThird (2 * D ^ (i + 1) : ℕ))) ^ (2 / 3 : ℝ)) ≤
      (ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ)) ^ (4 / 3 : ℝ) := by
  let K := (ENNReal.ofReal (readoutGammaSecond (2 * D ^ (i + 1) : ℕ))) ^ (1 / 3 : ℝ) *
    (ENNReal.ofReal (readoutGammaThird (2 * D ^ (i + 1) : ℕ))) ^ (2 / 3 : ℝ)
  have hSingle := readoutNearHalf_singleton_tariff (D := (D : ℝ)) (by exact_mod_cast hD)
    (i + 1) (by omega) (by omega)
  have hTariff : (5273 / 5000 : ℝ) / (41 / 40) ^ (i + 1 - 2) ≤
      (EightDimerCertificate.dimerTariff i j : ℝ) := by
    interval_cases i <;> interval_cases j <;> norm_num [EightDimerCertificate.dimerTariff]
  have hBound : K ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
    exact (by exact_mod_cast hSingle : K ^ (3 / 4 : ℝ) ≤ _).trans (ENNReal.ofReal_le_ofReal hTariff)
  have hPow := ENNReal.rpow_le_rpow hBound (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rwa [← ENNReal.rpow_mul, show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hPow

namespace ReadoutGraphDimer

open FrontierFive.Cut

attribute [local instance] endpointClosedFintype

omit [DecidableRel G.Adj] in
/-- The common internal bond is an additional closed leg at the active
site whenever its adjacent partner is inactive. -/
theorem inactivePartner_closedLegs (P : ReadoutGraphDimer G) {i j : Fin 2} (hij : i ≠ j)
    (T : Finset V) (hInactive : (P.vertex j).val ∉ T)
    (S : Finset P.outside.BoundaryEdge)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ T) :
    ∃ B : Finset (IncidentEdge G (P.vertex i).val),
      B.card = Fintype.card (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)) + 1 ∧
      ∀ e ∈ B, ∃ u, (P.vertex i).val ≠ u ∧ u ∉ T ∧ ∃ f : IncidentEdge G u, e.val = f.val := by
  classical
  let v := (P.vertex i).val
  let w := (P.vertex j).val
  have hv : v ∈ P.sites := by simpa [v, seedCut] using (P.vertex i).property
  have hvw : v ≠ w := by
    intro h
    exact hij (P.vertex.injective (Subtype.ext h))
  let E := P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)
  let emb : E ↪ IncidentEdge G v :=
    ⟨fun e ↦ ⟨e.val.val.val, e.val.property⟩, fun a b h ↦
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun e : IncidentEdge G v ↦ e.val) h)))⟩
  let shared : IncidentEdge G v := ⟨P.bond, (P.localBond i).property⟩
  let A := (Finset.univ : Finset E).map emb
  have hInt : P.bond.val.1 ∈ P.sites ∧ P.bond.val.2 ∈ P.sites := by
    have hb := (P.localBond i).val.property
    change P.bond.val.1 ∉ P.sitesᶜ ∧ P.bond.val.2 ∉ P.sitesᶜ at hb
    simpa only [Finset.mem_compl, not_not] using hb
  have hNot : shared ∉ A := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
    have hEb : e.val.val.val = P.bond := congrArg (fun e : IncidentEdge G v ↦ e.val) he
    have hE := e.val.val.property
    change P.outside.IsBoundary e.val.val.val at hE
    rw [hEb] at hE
    exact hE.elim (fun h ↦ h.2 hInt.2) (fun h ↦ h.1 hInt.1)
  refine ⟨insert shared A, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hNot, Finset.card_map, Finset.card_univ]
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hA
    · exact ⟨w, hvw, hInactive, ⟨⟨P.bond, (P.localBond j).property⟩, rfl⟩⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hA
      let e : P.outside.BoundaryEdge := a.val.val
      rcases e.property with ⟨_, hsurv⟩ | ⟨hsurv, _⟩
      · let b : P.outside.Remaining := ⟨e.val.val.2, hsurv⟩
        have hne : v ≠ b.val := by
          intro he
          change v = e.val.val.2 at he
          apply hsurv
          change e.val.val.2 ∈ P.sites
          rwa [← he]
        exact ⟨b.val, hne, hClosed e a.property b (Or.inr rfl), ⟨⟨e.val, Or.inr rfl⟩, rfl⟩⟩
      · let b : P.outside.Remaining := ⟨e.val.val.1, hsurv⟩
        have hne : v ≠ b.val := by
          intro he
          change v = e.val.val.1 at he
          apply hsurv
          change e.val.val.1 ∈ P.sites
          rwa [← he]
        exact ⟨b.val, hne, hClosed e a.property b (Or.inl rfl), ⟨⟨e.val, Or.inl rfl⟩, rfl⟩⟩

set_option maxHeartbeats 1400000 in
/-- The same ordinary dimer tariff applies if exactly one of the
two original adjacent sites is active. -/
theorem readoutCut_one_active_dimer_tariff (P : ReadoutGraphDimer G) (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    {i j : Fin 2} (hij : i ≠ j) (hActive : (P.vertex i).val ∈ U)
    (hInactive : (P.vertex j).val ∉ U) (hTraced : h (P.vertex i).val = none)
    (S : Finset P.outside.BoundaryEdge)
    {n m : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3) (hm : 1 ≤ m) (hm' : m ≤ 3)
    (hc : Fintype.card (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)) = n)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      ((ENNReal.ofReal (EightDimerCertificate.dimerTariff n m : ℝ)) ^ (4 / 3 : ℝ)) := by
  classical
  let v := (P.vertex i).val
  let w := (P.vertex j).val
  let T := U \ P.sites
  change v ∈ U at hActive
  change w ∉ U at hInactive
  have hvw : v ≠ w := fun he ↦ hij (P.vertex.injective (Subtype.ext he))
  have hShape : P.sites = {v, w} := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · exact Finset.pair_comm _ _
    · exact (hij rfl).elim
  have hv : v ∉ T := by simp [T, hShape]
  have hw : w ∉ T := fun hw ↦ hInactive (Finset.mem_sdiff.mp hw).1
  have hEq : insert v T = U := by
    ext t
    by_cases ht : t = v
    · simpa [ht] using hActive
    by_cases htw : t = w
    · simp [T, hShape, htw, Ne.symm hvw, hInactive]
    · simp [T, hShape, ht, htw]
  obtain ⟨B, hCard, hB⟩ := P.inactivePartner_closedLegs hij T hw S
    (fun e he u hu hmem ↦ hClosed e he u hu (Finset.mem_sdiff.mp hmem).1)
  have hSize : 3 < 2 * D ^ B.card := by
    have hpow := Nat.pow_le_pow_right (by omega : 0 < D) (show 1 ≤ B.card by omega)
    rw [pow_one] at hpow
    omega
  have hBound := readoutCut_dimer_one_active_moment hq hq₁ (by omega : D ≠ 0) h T v w hv hw hTraced B hSize hB
  rw [← hShape, hEq, hCard, hc] at hBound
  unfold ReadoutCutRatioMoment at hBound ⊢
  exact hBound.mono fun _ hy ↦ hy.trans (oneActive_dimer_gamma_tariff hD hn hn' hm hm')

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn

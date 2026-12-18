import PEPSProofs.BornTiltSupportOptimized

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem one_le_bornSupportTreeMessage {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 ≤ bornSupportTreeMessage d n := by
  let σ := bornTwoHoleFrozenSpin 0 0
  have hσ : σ ∈ wickSpinStates := bornTwoHoleFrozenSpin_mem 0 0
  refine le_trans ?_ (bornSupportTreeMessage_row_le d n hσ)
  have h := Finset.single_le_sum (f := fun τ ↦
    bornSupportRelativeSiteWeight n τ * wickSpinEdgeWeight d σ τ)
    (fun τ _ ↦ mul_nonneg (by unfold bornSupportRelativeSiteWeight; positivity)
      (wickSpinEdgeWeight_nonneg hd σ τ)) hσ
  have hL : wickSpinLength σ = 1 := bornTwoHoleFrozenSpin_length 0 0
  have hRow : bornSupportRelativeSiteWeight n σ = 1 := by
    simp only [bornSupportRelativeSiteWeight, hL, Nat.sub_self, pow_zero]
  have hEdge : wickSpinEdgeWeight d σ σ = 1 := by
    simp [wickSpinEdgeWeight, wickSpinDistance, wickSpinLength]
  simpa only [hRow, hEdge, mul_one] using h


private theorem supportRing_ordinary_partition {V : Type*} [DecidableEq V]
    (B U K : Finset V) (hKU : K ⊆ U) :
    ((B ∩ U) \ K).card + (B \ U).card = (B \ K).card := by
  have hIn : (B \ K) ∩ U = (B ∩ U) \ K := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hOut : (B \ K) \ U = B \ U := by
    ext i
    have hi : i ∈ K → i ∈ U := fun h ↦ hKU h
    simp only [Finset.mem_sdiff]
    tauto
  have h := Finset.card_inter_add_card_sdiff (B \ K) U
  rw [hIn, hOut] at h
  exact h

/-- After the hole's ordinary charge, the two BFS coefficients can be
grouped as interior charges and worst-case ring charges. -/
theorem bornSupportGamma_ring_le {V : Type*} [DecidableEq V]
    (Γ B U K : Finset V) (hKU : K ⊆ U)
    {c c' c₁ : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hc₁ : 0 ≤ c₁) :
    c ^ (1 + (Γ \ K).card + ((B ∩ U) \ K).card) *
      c₁ ^ ((Γ ∩ K).card + (B ∩ K).card) * c' ^ (B \ U).card ≤
      (c * (c ^ (Γ \ K).card * c₁ ^ (Γ ∩ K).card)) *
        ((max c c') ^ (B \ K).card * (max c₁ c') ^ (B ∩ K).card) := by
  have hOrd :
      c ^ ((B ∩ U) \ K).card * c' ^ (B \ U).card ≤ (max c c') ^ (B \ K).card := by
    rw [← supportRing_ordinary_partition B U K hKU, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hc (le_max_left _ _) _)
      (pow_le_pow_left₀ hc' (le_max_right _ _) _) (by positivity)
      (pow_nonneg (hc.trans (le_max_left _ _)) _)
  have hMarked : c₁ ^ (B ∩ K).card ≤ (max c₁ c') ^ (B ∩ K).card :=
    pow_le_pow_left₀ hc₁ (le_max_left _ _) _
  calc
    _ = (c * (c ^ (Γ \ K).card * c₁ ^ (Γ ∩ K).card)) *
          ((c ^ ((B ∩ U) \ K).card * c' ^ (B \ U).card) * c₁ ^ (B ∩ K).card) := by
      simp only [pow_add, pow_one]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hOrd hMarked (by positivity) (pow_nonneg (hc.trans (le_max_left _ _)) _))
      (by positivity)

private theorem support_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (t : ℝ) :
    (x ^ n) ^ t = (x ^ t) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

/-- Distribute the simplified Gamma cost and the tree second moment
between ordinary and measured sites of the support and the ring. -/
theorem bornSupport_scaled_weights_le {V : Type*} [DecidableEq V]
    (Γ B U K : Finset V) (hKU : K ⊆ U) {boundary : ℕ} (hB : B.card ≤ boundary)
    {a d o k r₀ c c' c₁ s l : ℝ} (ha : 0 ≤ a) (hd : 1 ≤ d) (ho : 0 ≤ o) (hk : 0 ≤ k)
    (hr₀ : 0 ≤ r₀) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hc₁ : 0 ≤ c₁) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    let t := s / 2
    let u := l⁻¹
    (a * d⁻¹ ^ boundary * (k ^ (Γ ∩ K).card * o ^ (Γ \ K).card)) ^ t *
      (r₀ * (c ^ (1 + (Γ \ K).card + ((B ∩ U) \ K).card) *
        c₁ ^ ((Γ ∩ K).card + (B ∩ K).card) * c' ^ (B \ U).card)) ^ u ≤
      (a ^ t * (r₀ * c) ^ u) *
        ((o ^ t * c ^ u) ^ (Γ \ K).card * (k ^ t * c₁ ^ u) ^ (Γ ∩ K).card) *
        ((d⁻¹ ^ t * (max c c') ^ u) ^ (B \ K).card *
          (d⁻¹ ^ t * (max c₁ c') ^ u) ^ (B ∩ K).card) := by
  intro t u
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := inv_nonneg.mpr hl
  have hInv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd₀
  have hInv₁ : d⁻¹ ^ t ≤ 1 := Real.rpow_le_one hInv (inv_le_one_of_one_le₀ hd) ht
  have hBoundary : (d⁻¹ ^ t) ^ boundary ≤ (d⁻¹ ^ t) ^ B.card :=
    pow_le_pow_of_le_one (Real.rpow_nonneg hInv _) hInv₁ hB
  have hCount : (B \ K).card + (B ∩ K).card = B.card := Finset.card_sdiff_add_card_inter _ _
  have hAct :
      (a * d⁻¹ ^ boundary * (k ^ (Γ ∩ K).card * o ^ (Γ \ K).card)) ^ t ≤
        a ^ t * ((d⁻¹ ^ t) ^ (B \ K).card * (d⁻¹ ^ t) ^ (B ∩ K).card) *
          ((k ^ t) ^ (Γ ∩ K).card * (o ^ t) ^ (Γ \ K).card) := by
    repeat' rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [support_pow_rpow hInv, support_pow_rpow hk, support_pow_rpow ho, ← pow_add, hCount]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBoundary (by positivity))
      (by positivity)
  have hM :
      (r₀ * (c ^ (1 + (Γ \ K).card + ((B ∩ U) \ K).card) *
        c₁ ^ ((Γ ∩ K).card + (B ∩ K).card) * c' ^ (B \ U).card)) ^ u ≤
        (r₀ * c) ^ u * ((c ^ u) ^ (Γ \ K).card * (c₁ ^ u) ^ (Γ ∩ K).card) *
          (((max c c') ^ u) ^ (B \ K).card * ((max c₁ c') ^ u) ^ (B ∩ K).card) := by
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (bornSupportGamma_ring_le Γ B U K hKU hc hc' hc₁) hr₀) hu).trans_eq ?_
    repeat' rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [support_pow_rpow hc, support_pow_rpow hc₁,
      support_pow_rpow (hc.trans (le_max_left _ _)), support_pow_rpow (hc₁.trans (le_max_left _ _))]
    ac_rfl
  refine (mul_le_mul hAct hM (by positivity) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ac_rfl

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] in
private theorem activityTreeProduct_split (Γ K : Finset V) :
    let n (x : V) := if x ∈ K then 1 else p
    (∏ x ∈ Γ, bornSupportTreeMessage D (n x) / (n x : ℝ)) =
      bornSupportTreeMessage D 1 ^ (Γ ∩ K).card *
        (bornSupportTreeMessage D p / (p : ℝ)) ^ (Γ \ K).card := by
  intro n
  have hn (x : V) : bornSupportTreeMessage D (n x) / (n x : ℝ) =
      if x ∈ K then bornSupportTreeMessage D 1 else bornSupportTreeMessage D p / (p : ℝ) := by
    by_cases hx : x ∈ K <;> simp [n, hx]
  have hDiff : Γ \ (Γ ∩ K) = Γ \ K := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  simp only [hn, Finset.prod_ite, Finset.prod_const, Finset.filter_not, Finset.filter_mem_eq_inter, hDiff]

/-- Real integrated moment bound with each ordinary and measured interior
and ring charge in the form used to sum connected supports. -/
theorem bornDefectSupportTerm_integral_le_scaled
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hvU : v ∉ U) (hwU : w ∉ U)
    (hHK : H ⊆ K) (hKU : K ⊆ U) (hS : S ∈ crossRatioSupports G U v w)
    (hConn : (G.induce (S : Set V)).Connected) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let q := 2 * s * l
    let t := s / 2
    let u := l⁻¹
    let c := BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l
    let c' := BornDeletionGammaPair.optimum (p * D) l
    let c₁ := max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
      (BornDeletionGammaTriple.optimum D D (p * D) q l)
    let root := BornDeletionGammaPair.optimum p l
    let Γ := (S.erase v).erase w
    let B := neighborhoodRing G S
    let o := bornSupportTreeMessage D p / (p : ℝ)
    let k := bornSupportTreeMessage D 1
    let F := fun z : gaussianGraphSamples G D p ↦ |bornDefectSupportTerm K a U S v w z| ^ s
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    c < ⊤ → c' < ⊤ → c₁ < ⊤ →
      Integrable F ν ∧
      (∫ z, F z ∂ν) ≤
        ((8 / (p : ℝ) ^ 2) ^ t * (root.toReal * c.toReal) ^ u) *
          ((o ^ t * c.toReal ^ u) ^ (Γ \ K).card * (k ^ t * c₁.toReal ^ u) ^ (Γ ∩ K).card) *
          (((D : ℝ)⁻¹ ^ t * (max c.toReal c'.toReal) ^ u) ^ (B \ K).card *
            ((D : ℝ)⁻¹ ^ t * (max c₁.toReal c'.toReal) ^ u) ^ (B ∩ K).card) := by
  classical
  intro l q t u c c' c₁ root Γ B o k F ν hc hc' hc₁
  let M := root * c ^ (1 + (Γ \ K).card + ((B ∩ U) \ K).card) *
    c₁ ^ ((Γ ∩ K).card + (B ∩ K).card) * c' ^ (B \ U).card
  let T := 8 / (p : ℝ) ^ 2 * (D : ℝ)⁻¹ ^ supportBoundaryCount G S *
    (k ^ (Γ ∩ K).card * o ^ (Γ \ K).card)
  have hl : 0 < l := div_pos (by norm_num) (by linarith)
  have hl₁ : 1 ≤ l := (le_div_iff₀ (by linarith : 0 < 2 - s)).2 (by linarith)
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hlp : l < (p : ℝ) :=
    ((div_lt_iff₀ (by linarith : 0 < 2 - s)).2 (by linarith) : l < 2).trans_le hp₂
  have hRoot : root < ⊤ := BornDeletionGammaPair.optimum_lt_top_of_one_le_lt hl₁ hlp
  have hM : M < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hRoot (ENNReal.pow_lt_top hc))
      (ENNReal.pow_lt_top hc₁)) (ENNReal.pow_lt_top hc')
  have ho : 0 ≤ o := div_nonneg (bornSupportTreeMessage_nonneg (Nat.cast_nonneg D) _) (Nat.cast_nonneg p)
  have hk : 0 ≤ k := bornSupportTreeMessage_nonneg (Nat.cast_nonneg D) _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ 1 / (2 * l) := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpow : M ^ (1 / (2 * l)) * M ^ (1 / (2 * l)) = M ^ u := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hE hE]
    congr 1
    dsimp [u]
    field_simp [hl.ne']
    norm_num
  have hActual := bornDefectSupportTerm_fractional_lintegral_le_optimizedGamma
    hD hp H K y a U S v w hvw hvU hwU hHK hKU hS hConn hs hs₁ hc hc' hc₁
  have hBound : (∫⁻ z, ENNReal.ofReal (F z) ∂ν) ≤
      (ENNReal.ofReal T) ^ t * M ^ (1 / (2 * l)) * M ^ (1 / (2 * l)) := by
    simpa only [T, k, o, activityTreeProduct_split] using hActual
  have hFrac : (∫⁻ z, ENNReal.ofReal (F z) ∂ν) ≤ (ENNReal.ofReal T) ^ t * M ^ u := by
    rwa [mul_assoc, hpow] at hBound
  have hFinite : (ENNReal.ofReal T) ^ t * M ^ u < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht ENNReal.ofReal_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg hu hM.ne)
  have hf₀ (z) : 0 ≤ F z := Real.rpow_nonneg (abs_nonneg _) _
  have hf : Measurable F :=
    ((continuous_abs.measurable.comp (measurable_bornDefectSupportTerm K a U S v w)).pow_const s)
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (hf₀ _)] using
      integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable (hFrac.trans_lt hFinite).ne
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable]
    have hReal := ENNReal.toReal_mono hFinite.ne hFrac
    have hR : (∫⁻ z, ENNReal.ofReal (F z) ∂ν).toReal ≤ T ^ t * M.toReal ^ u := by
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT] using hReal
    refine hR.trans ?_
    simpa only [T, M, ENNReal.toReal_mul, ENNReal.toReal_pow, mul_assoc] using
      bornSupport_scaled_weights_le Γ B U K hKU (neighborhoodRing_card_le G S)
        (by positivity : 0 ≤ 8 / (p : ℝ) ^ 2)
        (by exact_mod_cast (show 1 ≤ D by omega) : (1 : ℝ) ≤ D) ho hk
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs.le hl.le

end PEPSProofs.ReadoutBorn

import PEPSProofs.TorusGaussianPrefix

/-! Bridge from the single-site trace distance to cross-ratios of the actual
partition functions. The distance decay supplied by the deletion proof is a
separate input to this lemma. -/

open MeasureTheory

namespace PEPSProofs

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- The cross-ratio for the same graph input with neither, one, or both
of the displayed sites retained. -/
noncomputable def gaussianGraphCrossRatio (U : Finset V) (v w : V)
    (x : gaussianGraphSamples G D p) : ℝ :=
  let F := partialContraction (gaussianGraphRows x)
  (F (insert v (insert w U)) * F U) / (F (insert v U) * F (insert w U))

theorem gaussianGraph_crossRatio_bound (hD : D ≠ 0) (hp : 1 < p) (U : Finset V) (v w : V)
    (hv : v ∉ U) (hv' : v ≠ w) :
    let q := gaussianGraphCrossRatio (G := G) (D := D) (p := p) U v w
    let μ := gaussianGraphLaw G D p
    Integrable (fun x ↦ |q x - 1|) μ ∧ Integrable (fun x ↦ |Real.log (q x)|) μ ∧
      ((∫ x, |q x - 1| ∂μ) + ∫ x, |Real.log (q x)| ∂μ) ≤
        (2 * ((p : ℝ) / (p - 1))) * ∫ x, gaussianCavityDistance U (insert w U) v x ∂μ := by
  let μ := gaussianGraphLaw G D p
  let q := gaussianGraphCrossRatio (G := G) (D := D) (p := p) U v w
  let base := fun x : gaussianGraphSamples G D p ↦
    partialContraction (gaussianGraphRows x) (insert v U) / partialContraction (gaussianGraphRows x) U
  let added := fun x : gaussianGraphSamples G D p ↦
    partialContraction (gaussianGraphRows x) (insert v (insert w U)) /
      partialContraction (gaussianGraphRows x) (insert w U)
  have hnot : v ∉ insert w U := by simp [hv', hv]
  obtain ⟨relInt, relBound⟩ := gaussianGraph_relative_insert_bound (G := G) hD hp U (insert w U) v hv hnot
  obtain ⟨logInt, logBound⟩ := gaussianGraph_log_insert_bound (G := G) hD hp U (insert w U) v hv hnot
  have hpos := gaussianGraph_partialContraction_ae_pos (G := G) hD hp
  have hrel : (fun x ↦ |added x / base x - 1|) =ᵐ[μ] fun x ↦ |q x - 1| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, q, gaussianGraphCrossRatio]
    congr 2
    field_simp [hx U |>.ne', hx (insert v U) |>.ne', hx (insert w U) |>.ne']
  have hlog : (fun x ↦ |Real.log (added x) - Real.log (base x)|) =ᵐ[μ]
      fun x ↦ |Real.log (q x)| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, q, gaussianGraphCrossRatio]
    rw [log_cross_ratio (hx _).ne' (hx _).ne' (hx _).ne' (hx _).ne']
  refine ⟨relInt.congr hrel, logInt.congr hlog, ?_⟩
  change ((∫ x, |q x - 1| ∂μ) + ∫ x, |Real.log (q x)| ∂μ) ≤ _
  rw [← integral_congr_ae hrel, ← integral_congr_ae hlog, mul_assoc, two_mul]
  exact add_le_add relBound logBound

theorem gaussianCavityDistance_triangle (A B C : Finset V) (v : V)
    (x : gaussianGraphSamples G D p) :
    gaussianCavityDistance A C v x ≤ gaussianCavityDistance A B v x + gaussianCavityDistance B C v x := by
  let state := fun U ↦ gaussianGraphCavityState (gaussianGraphRows x) U v
  change Matrix.traceNorm (state C - state A) ≤
    Matrix.traceNorm (state B - state A) + Matrix.traceNorm (state C - state B)
  rw [show state C - state A = (state B - state A) + (state C - state B) by abel]
  exact Matrix.traceNorm_add_le _ _

theorem gaussianCavityDistance_symm (A B : Finset V) (v : V) (x : gaussianGraphSamples G D p) :
    gaussianCavityDistance A B v x = gaussianCavityDistance B A v x := by
  let R := fun U ↦ gaussianGraphCavityState (gaussianGraphRows x) U v
  change Matrix.traceNorm (R B - R A) = Matrix.traceNorm (R A - R B)
  rw [show R B - R A = (-1 : ℂ) • (R A - R B) by simp, Matrix.traceNorm_smul]
  simp

/-- Restore omitted sites one at a time in the same realization. -/
theorem gaussianCavityDistance_restore (hD : D ≠ 0) (hp : 1 < p)
    (U W : Finset V) (v : V) (hv : v ∉ U) (hw : v ∉ W) (budget : V → ℝ)
    (hnonneg : ∀ w, 0 ≤ budget w)
    (hstep : ∀ (S : Finset V) (w : V), v ∉ S → w ∈ W → w ∉ S →
      (∫ x, gaussianCavityDistance S (insert w S) v x ∂gaussianGraphLaw G D p) ≤ budget w) :
    (∫ x, gaussianCavityDistance U (U ∪ W) v x ∂gaussianGraphLaw G D p) ≤ ∑ w ∈ W, budget w := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [gaussianCavityDistance]
  | @insert w W hw' ih =>
    have hwv : w ≠ v := fun h ↦ hw (h ▸ Finset.mem_insert_self w W)
    have hvW : v ∉ W := fun h ↦ hw (Finset.mem_insert_of_mem h)
    have hvS : v ∉ U ∪ W := by simp [hv, hvW]
    have hvT : v ∉ insert w (U ∪ W) := by simp [hwv.symm, hvS]
    have hprev := ih hvW (fun S u hvS hu huS ↦ hstep S u hvS (Finset.mem_insert_of_mem hu) huS)
    rw [Finset.union_insert, Finset.sum_insert hw']
    by_cases hmem : w ∈ U ∪ W
    · rw [Finset.insert_eq_of_mem hmem]
      exact hprev.trans (le_add_of_nonneg_left (hnonneg w))
    · have h1 := integrable_gaussianCavityDistance (G := G) hD hp U (U ∪ W) v hv hvS
      have h2 := integrable_gaussianCavityDistance (G := G) hD hp (U ∪ W) (insert w (U ∪ W)) v hvS hvT
      have h3 := integrable_gaussianCavityDistance (G := G) hD hp U (insert w (U ∪ W)) v hv hvT
      refine (integral_mono h3 (h1.add h2) (fun x ↦ gaussianCavityDistance_triangle _ _ _ _ x)).trans ?_
      change (∫ x, gaussianCavityDistance U (U ∪ W) v x +
        gaussianCavityDistance (U ∪ W) (insert w (U ∪ W)) v x ∂gaussianGraphLaw G D p) ≤ _
      rw [integral_add h1 h2]
      exact (add_le_add hprev (hstep _ _ hvS (Finset.mem_insert_self _ _) hmem)).trans_eq (add_comm _ _)

end PEPSProofs

namespace PEPSProofs

open TNLean.PEPS (TorusVertex torusGraph)

variable {L p : ℕ} [NeZero L] [Fact (1 < L)]

/-- The single-site response supplied by the frontier deletion estimates. -/
def FiveFullSingleSiteDecay (L p : ℕ) [NeZero L] [Fact (1 < L)] (C β : ℝ) : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
    (∫ x, gaussianCavityDistance U (insert w U) v x ∂gaussianGraphLaw (torusGraph L L) 5 p) ≤
      C * Real.exp (-β * ((torusGraph L L).dist v w : ℝ))

private theorem fiveFull_site_outside_ball {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hconn : (torusGraph L L).Connected) (hsite : FiveFullSingleSiteDecay L p C β)
    (S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (r : ℕ) (hv : v ∉ S) (hw : w ∉ S)
    (hvw : v ≠ w) (haway : w ∉ torusPrefixBall v r) :
    (∫ x, gaussianCavityDistance S (insert w S) v x ∂gaussianGraphLaw (torusGraph L L) 5 p) ≤
      C * Real.exp (-β * r) := by
  have hd : ¬ (torusGraph L L).edist v w ≤ r := by simpa [torusPrefixBall] using haway
  rw [← (hconn.preconnected v w).coe_dist_eq_edist] at hd
  have hdNat : r < (torusGraph L L).dist v w := by simpa using hd
  have hdist : (r : ℝ) ≤ (torusGraph L L).dist v w := by exact_mod_cast hdNat.le
  refine (hsite S v w hvw hv hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  exact mul_le_mul_of_nonpos_left hdist (neg_nonpos.mpr hβ)

/-- Restoring at most `L²` omitted sites suffices for a polynomial cost bound. -/
theorem fiveFull_prefixLocality_of_singleSite (hp : 1 < p) {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hconn : (torusGraph L L).Connected) (hsite : FiveFullSingleSiteDecay L p C β) :
    TorusActualPrefixLocality L 5 p ((L * L : ℕ) * C) β := by
  intro i r _ _
  let v := (rowMajorIndex L).symm i
  let U := localRowMajorPrefix i r
  let P := rowMajorPrefix L i
  let W := P \ U
  have hvU : v ∉ U := root_not_mem_localRowMajorPrefix i r
  have hvP : v ∉ P := root_not_mem_rowMajorPrefix L i
  have hvW : v ∉ W := fun h ↦ hvP (Finset.mem_sdiff.mp h).1
  let b := C * Real.exp (-β * r)
  have hb : 0 ≤ b := mul_nonneg hC (Real.exp_nonneg _)
  have hstep : ∀ (S : Finset (TorusVertex L L)) w, v ∉ S → w ∈ W → w ∉ S →
      (∫ x, gaussianCavityDistance S (insert w S) v x ∂gaussianGraphLaw (torusGraph L L) 5 p) ≤ b := by
    intro S w hvS hwW hwS
    have hwv : v ≠ w := fun h ↦ hvW (h ▸ hwW)
    obtain ⟨hwP, hwU⟩ := Finset.mem_sdiff.mp hwW
    have haway : w ∉ torusPrefixBall v r := fun hw ↦ hwU (Finset.mem_inter.mpr ⟨hwP, hw⟩)
    exact fiveFull_site_outside_ball hC hβ hconn hsite S v w r hvS hwS hwv haway
  have hrestore := gaussianCavityDistance_restore (G := torusGraph L L) (D := 5) (p := p)
    (by decide) hp U W v hvU hvW (fun _ ↦ b) (fun _ ↦ hb) hstep
  have hU : U ⊆ P := fun _ h ↦ (Finset.mem_inter.mp h).1
  have hUP : U ∪ W = P := Finset.union_sdiff_of_subset hU
  rw [hUP] at hrestore
  have hcard : (W.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [TorusVertex] using W.card_le_univ : W.card ≤ L * L)
  change (∫ x, gaussianCavityDistance P U v x ∂gaussianGraphLaw (torusGraph L L) 5 p) ≤ _
  simp_rw [gaussianCavityDistance_symm P U v]
  calc
    _ ≤ ∑ _ ∈ W, b := hrestore
    _ = W.card * b := by simp
    _ ≤ ((L * L : ℕ) : ℝ) * b := mul_le_mul_of_nonneg_right hcard hb
    _ ≤ _ := by
      dsimp only [b]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (by positivity)

end PEPSProofs

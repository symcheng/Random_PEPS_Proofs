import PEPSProofs.DenseBathRateCertificate
import PEPSProofs.BornTiltSupportAssembly
import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.ReadoutWickFieldPeeling
import PEPSProofs.CheckerboardGaugeMoment

/-! The dense-bath spin estimate with the two-predecessor bound. -/

open TNLean.PEPS (TorusVertex torusGraph)
open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem denseBath_spin_ge_one {d : ℝ} (hd : 0 < d) :
    1 ≤ denseBathSpin d := by
  unfold denseBathSpin
  exact Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)

private theorem spinCharge_le_denseBathSpin {d : ℝ} (hd : 0 < d) :
    spinCharge d ≤ denseBathSpin d := by
  have hEq : denseBathSpin d - spinCharge d = 1 / d ^ 2 + 2 / d ^ 3 := by
    norm_num [denseBathSpin, spinCharge, Finset.prod_range_succ]
    ring
  linarith only [hEq, show 0 ≤ 1 / d ^ 2 + 2 / d ^ 3 by positivity]

section Spin

variable {V : Type*} [Fintype V] [LinearOrder V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {D p : ℕ}

/-- Extract the physical factor before estimating the spin partition sum.
Only the frozen value at the first hole is needed in that sum. -/
theorem denseBath_orientation_le_frozen {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (D : ℕ) (K : Finset V) (a : K → Fin p) (S : Finset V) (v w : V) (r t : Fin 2)
    (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S) :
    bornTwoHoleOrientationMoment G D K a S v w r t ≤
      (1 / (q : ℝ)) ^ (S \ K).card *
        ∑ σ ∈ (wickSupportFields S).filter (fun σ ↦ σ v = bornTwoHoleFrozenSpin r t),
          wickGraphSpinWeight G D σ := by
  classical
  let F := (wickSupportFields S).filter (fun σ ↦ σ v = bornTwoHoleFrozenSpin r t)
  let A := (1 / (q : ℝ)) ^ (S \ K).card
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp₂ : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hWeight (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
      (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) ≤ A := by
    have hσ' : (∀ x ∈ S, σ x ∈ wickSpinStates) ∧ (∀ x ∉ S, σ x = 1) :=
      (Finset.mem_filter.mp hσ).2
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun x _ hx ↦ by simp [hσ'.2 x hx, wickSpinLength])]
    calc
      _ ≤ ∏ x ∈ S, if x ∈ K then (1 : ℝ) else 1 / (q : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro x _
          positivity
        · intro x hx
          by_cases hxK : x ∈ K
          · simp [bornSupportOutcome, bornSupportRowCount, hxK]
          · simp only [bornSupportOutcome, bornSupportRowCount, dite_eq_right hxK, ite_eq_right hxK]
            have hInv : (p : ℝ)⁻¹ ≤ 1 / (q : ℝ) := by
              rw [← one_div]
              exact div_le_div_of_nonneg_left one_pos.le (by linarith) hp₂
            have hLength := wickSpinLength_pos_of_mem _ (hσ'.1 x hx)
            exact (pow_le_pow_of_le_one (inv_nonneg.mpr hp₀.le)
              (inv_le_one_of_one_le₀ (by linarith))
              (show 1 ≤ wickSpinLength (σ x) from hLength)).trans (by simpa only [pow_one] using hInv)
      _ = A := by
        have hFilter : S.filter (fun x ↦ x ∉ K) = S \ K := by ext; simp
        rw [Finset.prod_ite]
        simp [A, hFilter]
  have hSet : bornTwoHoleFields S v w r t ⊆ F := by
    intro σ hσ
    obtain ⟨hFields, hr, _⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hFields, hr⟩
  calc
    _ ≤ ∑ σ ∈ bornTwoHoleFields S v w r t,
        (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
          wickGraphSpinWeight G D σ := bornTwoHoleOrientationMoment_le_fields K a S v w r t hvw hv hw
    _ ≤ ∑ σ ∈ bornTwoHoleFields S v w r t, A * wickGraphSpinWeight G D σ :=
      Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_right
        (hWeight σ (Finset.mem_filter.mp hσ).1) (wickGraphSpinWeight_nonneg (by positivity) σ)
    _ ≤ A * ∑ σ ∈ F, wickGraphSpinWeight G D σ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hSet fun σ _ _ ↦
        wickGraphSpinWeight_nonneg (by positivity) σ

/-- Remove site weights after charging one inverse physical dimension per
bath site. Keep a frozen root and use the one- and two-predecessor Wick bounds
on any opened subgraph. Both holes are allowed to be projected. -/
theorem denseBath_bornTwoHoleOrientationMoment_le_of_peeling {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hJ : J ≤ G) (hD : 0 < D) (K : Finset V) (a : K → Fin p)
    (S : Finset V) (v w : V) (r t : Fin 2) (hvw : v ≠ w) (hw : w ∈ S) {k : ℕ}
    (hPeel : RootedPeeling J v S k) :
    bornTwoHoleOrientationMoment G D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ supportBoundaryCount G S) *
        (spinCharge D ^ k * spinCharge ((D : ℝ) ^ 2) ^ (S.card - 1 - k)) := by
  classical
  let F := (wickSupportFields S).filter (fun σ ↦ σ v = bornTwoHoleFrozenSpin r t)
  let b := ((D : ℝ)⁻¹) ^ supportBoundaryCount G S
  let A := (1 / (q : ℝ)) ^ (S \ K).card
  have hv := (rootedPeeling_root_card J hPeel).1
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hRaw := rootedWickSpinSum_le J hPeel hD₁ (bornTwoHoleFrozenSpin r t) (fun _ _ ↦ 1)
    (c := 1) (u := 1) (by simp) le_rfl (by norm_num) (by simp)
  have hRoot : (∑ σ ∈ F, wickInteriorWeight J D S σ) ≤
      spinCharge D ^ k * spinCharge ((D : ℝ) ^ 2) ^ (S.card - 1 - k) := by
    dsimp only [F]
    rw [sum_wickInteriorWeight_fixed_root J D S hv (bornTwoHoleFrozenSpin_mem r t)]
    simpa using hRaw
  refine (denseBath_orientation_le_frozen (G := G) hq hqp D K a S v w r t hvw hv hw).trans ?_
  rw [mul_assoc A b]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hRoot (by dsimp [b]; positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ hσ ↦ (wickGraphSpinWeight_le_peeled hJ hD₁ S
    (Finset.mem_filter.mp hσ).1).trans_eq (mul_comm _ _)

end Spin

/-- The ordinary rows keep the box-profile estimate. The gauged rows
trade a seam factor for a smaller perimeter cost. -/
inductive DenseBathSpinRule
  | ordinary
  | gauged

namespace DenseBathSpinRule

def bulk : DenseBathSpinRule → ℝ → ℝ
  | ordinary, d => denseBathSpin (d ^ 2)
  | gauged, d => CheckerboardGauge.charge d

def edge : DenseBathSpinRule → ℝ → ℝ
  | ordinary, d => denseBathSpin d
  | gauged, _ => 1

def seam : DenseBathSpinRule → ℝ → ℝ
  | ordinary, d => denseBathSpin d
  | gauged, _ => 4

theorem bounds (m : DenseBathSpinRule) {d : ℝ} (hd : 0 < d) :
    1 ≤ m.bulk d ∧ 1 ≤ m.edge d ∧ 1 ≤ m.seam d := by
  cases m
  · exact ⟨denseBath_spin_ge_one (by positivity : 0 < d ^ 2), denseBath_spin_ge_one hd,
      denseBath_spin_ge_one hd⟩
  · exact ⟨CheckerboardGauge.charge_ge_one hd, le_rfl, by norm_num [seam]⟩

end DenseBathSpinRule

section Torus

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
variable {D p : ℕ}

/-- The dense-bath second-moment spin factor for one diagonal orientation.
The support boundary and seam term are taken in the original torus. -/
theorem denseBath_bornTwoHoleOrientationMoment_le_torus {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : 0 < D) (K : Finset (TorusVertex L L)) (a : K → Fin p)
    (S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (r t : Fin 2) (hvw : v ≠ w)
    (hv : v ∈ S) (hw : w ∈ S) (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    let b := supportBoundaryCount (torusGraph L L) S
    bornTwoHoleOrientationMoment (torusGraph L L) D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (denseBathSpin D ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) *
          denseBathSpin ((D : ℝ) ^ 2) ^ S.card) := by
  intro b
  obtain ⟨J, dec, k, hJ, hPeel, hP⟩ := torus_rootedDeletionPeeling S ⟨v, hv⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ d (torusGraph L L) _ S) hDec
  have hDiff := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @SDiff.sdiff (Finset (TorusVertex L L)) (@Finset.instSDiff _ d) S K) hDec
  have hPeel' : @RootedPeeling (TorusVertex L L) LinearOrder.toDecidableEq J dec v S k := by
    exact (congrArg (fun d ↦ @RootedPeeling (TorusVertex L L) d J dec v S k) hDec) ▸ hPeel
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
  have hP' : (2 * (k : ℝ) + 4) * L ≤ (b : ℝ) * L + 4 * S.card := by
    dsimp only [b]
    exact_mod_cast hP
  have hk : (k : ℝ) ≤ (b : ℝ) / 2 + 2 * (S.card : ℝ) / L := by
    rw [← le_div_iff₀ hL] at hP'
    rw [add_div, mul_div_cancel_right₀ _ hL.ne'] at hP'
    simp only [div_eq_mul_inv] at hP' ⊢
    linarith only [hP']
  have hOne : spinCharge (D : ℝ) ^ k ≤
      denseBathSpin D ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) := by
    refine (pow_le_pow_left₀ (by unfold spinCharge; positivity) (spinCharge_le_denseBathSpin hD₀) k).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (denseBath_spin_ge_one hD₀) hk
  have hTwo : spinCharge ((D : ℝ) ^ 2) ^ (S.card - 1 - k) ≤
      denseBathSpin ((D : ℝ) ^ 2) ^ S.card := by
    have hD₂ : 0 < (D : ℝ) ^ 2 := by positivity
    exact (pow_le_pow_left₀ (by unfold spinCharge; positivity)
      (spinCharge_le_denseBathSpin hD₂) _).trans
      (pow_le_pow_right₀ (denseBath_spin_ge_one hD₂) (by omega))
  have hSpin := denseBath_bornTwoHoleOrientationMoment_le_of_peeling hq hqp hJ hD K a S v w r t hvw hw hPeel'
  rw [← hBoundary, ← hDiff] at hSpin
  exact hSpin.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hOne hTwo (by unfold spinCharge; positivity) (by
      exact Real.rpow_nonneg (zero_le_one.trans (denseBath_spin_ge_one hD₀)) _))
      (show 0 ≤ (1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b by positivity))

theorem denseBath_gauge_orientation {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : 6 ≤ D) {R : ℝ} (hR : CheckerboardGauge.Discount D R)
    (K : Finset (TorusVertex L L)) (a : K → Fin p)
    (S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (r t : Fin 2) (hvw : v ≠ w)
    (hv : v ∈ S) (hw : w ∈ S) (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    let b := supportBoundaryCount (torusGraph L L) S
    bornTwoHoleOrientationMoment (torusGraph L L) D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (R ^ ((b : ℝ) / 2) * (4 : ℝ) ^ (2 * (S.card : ℝ) / L) *
          CheckerboardGauge.charge D ^ S.card) := by
  intro b
  have he := CheckerboardGauge.torus_fields (by exact_mod_cast hD : (6 : ℝ) ≤ D) hR
    S hv hS (bornTwoHoleFrozenSpin_mem r t)
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ d (torusGraph L L) _ S) hDec
  dsimp only at he
  rw [← hBoundary] at he
  simp only [mul_assoc] at he ⊢
  have hDiff := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @SDiff.sdiff (Finset (TorusVertex L L)) (@Finset.instSDiff _ d) S K) hDec
  have hF := denseBath_orientation_le_frozen (G := torusGraph L L) hq hqp D K a S v w r t
    hvw hv hw
  rw [← hDiff] at hF
  exact hF.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem denseBath_orientation_by_rule (rule : DenseBathSpinRule) {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : 0 < D) (hRule : rule = .gauged → 5 < D) (K : Finset (TorusVertex L L)) (a : K → Fin p)
    (S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (r t : Fin 2) (hvw : v ≠ w)
    (hv : v ∈ S) (hw : w ∈ S) (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    let b := supportBoundaryCount (torusGraph L L) S
    bornTwoHoleOrientationMoment (torusGraph L L) D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (rule.edge D ^ ((b : ℝ) / 2) * rule.seam D ^ (2 * (S.card : ℝ) / L) *
          rule.bulk D ^ S.card) := by
  intro b
  cases rule
  · have hd : 0 < (D : ℝ) := by positivity
    simp only [DenseBathSpinRule.edge, DenseBathSpinRule.seam, DenseBathSpinRule.bulk,
      ← Real.rpow_add (zero_lt_one.trans_le (denseBath_spin_ge_one hd))]
    exact denseBath_bornTwoHoleOrientationMoment_le_torus hq hqp hD K a S v w r t
      hvw hv hw hS
  · exact denseBath_gauge_orientation hq hqp (hRule rfl)
      (CheckerboardGauge.Discount.unit (by positivity : 0 < (D : ℝ))) K a S v w r t hvw hv hw hS

/-- The manuscript's factor-eight second moment for a connected torus
support, including either or both holes in the measurement profile. -/
theorem denseBath_crossRatioTwoHoleActivity_sq_lintegral_le (rule : DenseBathSpinRule)
    {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : 0 < D) (hRule : rule = .gauged → 5 < D)
    (K : Finset (TorusVertex L L)) (a : K → Fin p)
    (U S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports (torusGraph L L) U v w) :
    let G := torusGraph L L
    let b := supportBoundaryCount G S
    (∫⁻ z, ENNReal.ofReal
      (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w ^ 2)
        ∂gaussianGraphLaw G D p) ≤
      ENNReal.ofReal (8 * (((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (rule.edge D ^ ((b : ℝ) / 2) * rule.seam D ^ (2 * (S.card : ℝ) / L) *
          rule.bulk D ^ S.card))) := by
  intro G b
  obtain ⟨hvS, hwS, _, hSU⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hConn := bornSupportConnected_of_crossRatioSupports hS
  have h₀ := denseBath_orientation_by_rule rule hq hqp hD hRule K a S v w 0 0 hvw hvS hwS hConn
  have h₁ := denseBath_orientation_by_rule rule hq hqp hD hRule K a S v w 1 1 hvw hvS hwS hConn
  exact (crossRatioTwoHoleActivity_sq_lintegral_le_spin (zero_lt_one.trans (lt_of_lt_of_le (show 1 < q from hq) hqp)).ne' hD K a U S v w
    hvw hv hwS hSU).trans (ENNReal.ofReal_le_ofReal (by linarith only [h₀, h₁]))

set_option maxHeartbeats 800000 in
/-- Combine the original-torus spin estimate with the two localized
Born-weighted deletion integrals for the actual support contribution. -/
theorem denseBath_bornDefectSupportTerm_fractional_lintegral_le (rule : DenseBathSpinRule)
    {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : 0 < D) (hRule : rule = .gauged → 5 < D)
    (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports (torusGraph L L) U v w) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let G := torusGraph L L
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    let B (u : TorusVertex L L) :=
      letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
      let W := closedSupportNeighborhood G S
      ∫⁻ z, E z * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
        (Finset.univ \ W) (2 * s * l) l z ∂μ
    let b := supportBoundaryCount G S
    let M := 8 * (((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
      (rule.edge D ^ ((b : ℝ) / 2) * rule.seam D ^ (2 * (S.card : ℝ) / L) *
          rule.bulk D ^ S.card))
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      (ENNReal.ofReal M) ^ (s / 2) * B v ^ (1 / (2 * l)) * B w ^ (1 / (2 * l)) := by
  dsimp only
  exact bornDefectSupportTerm_fractional_lintegral_le_of_activity hD (lt_of_lt_of_le hq hqp) H K y a U S v w hS hs hs₁
    (denseBath_crossRatioTwoHoleActivity_sq_lintegral_le rule hq hqp hD hRule K a U S v w hvw hv hS)

end Torus

end PEPSProofs.ReadoutBorn

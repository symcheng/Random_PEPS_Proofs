import PEPSProofs.CheckerboardNeighborhoodPlan
import PEPSProofs.CheckerboardProfilePrices

/-! The two one-leg prices for the checkerboard at bond dimensions 6 through 14.
A traced target has at least twice as many rows as a selected target, even if
the prefix and the target use different profiles. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

variable {D : ℕ}

/-- With d closed indices the two traced inverse moments have shape pd.
The prefix may still be projected to a single physical row. -/
theorem traced_price {d f n : ℕ} (hdf : f ≤ d) (hf : 0 < f)
    (hmin : 6 < rows D * f) (hn : rows D * f ≤ n)
    {c : ℝ} (h₀ : 0 ≤ c)
    (hprice : (1 / (f : ℝ) + 1) * MixedProbe.inverseSix (rows D * (f : ℝ)) ≤ c ^ 2)
    {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hc : a ≤ 2 * l) :
    bornGammaMeanMoment n (-6) ^ (a / 6) *
      ENNReal.ofReal (1 / d + 1) ^ (l / 2) *
      bornGammaMeanMoment n (-6) ^ (l / 6) ≤ ENNReal.ofReal c ^ l := by
  have ht := hmin.trans_le hn
  have hn' : (rows D : ℝ) * f ≤ n := by exact_mod_cast hn
  have hmin : (6 : ℝ) < (rows D : ℝ) * f := by exact_mod_cast hmin
  have h₁ := MixedProbe.inverseSix_ge_one (hmin.trans_le hn')
  have h₂ := MixedProbe.inverseSix_antitone hmin hn'
  have hprice : Real.sqrt ((1 / d + 1) * MixedProbe.inverseSix n) ≤ c := by
    rw [Real.sqrt_le_iff]
    refine ⟨h₀, le_trans ?_ hprice⟩
    apply mul_le_mul _ h₂ (zero_le_one.trans h₁) (by positivity)
    exact add_le_add_left (div_le_div_of_nonneg_left zero_le_one
      (by positivity) (by exact_mod_cast hdf)) _
  refine le_trans ?_ (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hprice) hl)
  rw [MixedProbe.gamma_six (by omega : 6 < n), mul_comm (_ ^ (a / 6)),
    mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (by positivity) (zero_le_one.trans h₁)) (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * l = l / 2 by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h₁) (by linarith))

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ}

/-- This bound only requires that the target is traced. No relation
between the prefix H and target K is needed. -/
theorem traced_step (hd : 6 ≤ D) (hu : D ≤ 14) (hq : rows D ≤ p) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (X U : Finset V) (v : V) (hv : v ∉ U) (hvK : v ∉ K)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S) (hcard : 0 < S.card)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      ENNReal.ofReal (if S.card = 1 then single D * base D else base D) ^ l := by
  classical
  intro l
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hl, hl₂⟩ := denseBath_holder_bounds hs₁
  have hl₀ : 0 ≤ l := hl.le
  let b : ℝ := if v ∈ X then 2 * s * l else 0
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have hc : b ≤ 2 * l := by
    unfold b
    split
    · exact mul_le_mul_of_nonneg_right (by linarith) hl₀
    · positivity
  filter_upwards [bornTiltDeletionStep_closed_ae (by omega : D ≠ 0) (NeZero.ne p)
    H K y a X U v hv S hS (2 * s * l) l] with r ⟨T, B, Z, hT, ht, hB, htB, hZ, hz, he⟩
  rw [he]
  have hd₀ : 0 < D := by omega
  have hleg : D ≤ D ^ S.card := by
    simpa only [pow_one] using Nat.pow_le_pow_right hd₀ hcard
  have hpd := (shape hd).trans_le (Nat.mul_le_mul hq hleg)
  refine (MixedProbe.three_of_shape (by positivity : 0 < D ^ S.card) hpd
    T B Z hT ht hB htB hZ hz _ _ ?_ (bornSiteProfile_unit K a v)
    (bornSiteProfile_unit H y v) hb hl₀ hc hl₂).trans ?_
  · simpa only [bornSiteProfile, dite_eq_right hvK, bornClosedSiteShape] using hpd
  simp only [bornSiteProfile, dite_eq_right hvK, bornClosedSiteShape]
  obtain ⟨ha, _, hc'⟩ := costs hd hu
  split
  next =>
    exact traced_price hleg hd₀ (shape hd) (Nat.mul_le_mul hq hleg)
      (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hc'))
      (checked hd hu).2.2.2.1 hb hl₀ hc
  next h =>
    have h₂ := Nat.pow_le_pow_right hd₀ (show 2 ≤ S.card by omega)
    have hmin : 6 < rows D * (D ^ 2) :=
      (shape hd).trans_le (Nat.mul_le_mul_left _ (by nlinarith))
    refine traced_price h₂ (by positivity) hmin (Nat.mul_le_mul hq h₂)
      (zero_le_one.trans hc') ?_ hb hl₀ hc
    push_cast
    exact (checked hd hu).2.2.2.2.2.2.2.2.2.2

def charge (D : ℕ) (K X : Finset V) (B : ℝ≥0∞) (l : ℝ)
    (v : V) (_ : Finset V) (S : Finset (IncidentEdge G v)) : ℝ≥0∞ :=
  if S.card = 0 then if v ∈ X then ⊤ else B
  else if S.card = 1 then ENNReal.ofReal ((if v ∈ K then (single D) * (extra D) else (single D)) * (base D)) ^ l
  else ENNReal.ofReal (base D) ^ l

omit [Fintype V] [DecidableRel G.Adj] in
theorem charges (hd : 6 ≤ D) (hu : D ≤ 14) {K X : Finset V} (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (B : ℝ≥0∞) {l : ℝ} (hl : 0 ≤ l) :
    CheckerboardPlan.Charges (charge (G := G) D K X B l) K
      (ENNReal.ofReal (single D) ^ l) (ENNReal.ofReal (extra D) ^ l) (ENNReal.ofReal (base D) ^ l) := by
  have hone (x : ℝ) (hx : 1 ≤ x) : 1 ≤ ENNReal.ofReal x ^ l := by
    rw [← ENNReal.one_rpow l]
    exact ENNReal.rpow_le_rpow (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx) hl
  obtain ⟨ha, hf, hc⟩ := (costs hd hu)
  refine ⟨hK, hone _ ha, hone _ hf, hone _ hc, ?_, ?_⟩
  · intro v U S _ _ hcard
    simp only [charge, hcard, one_ne_zero, ite_false, ite_true]
    split <;> simp only [ENNReal.ofReal_mul (zero_le_one.trans ha),
      ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hf)),
      ENNReal.mul_rpow_of_nonneg _ _ hl, le_refl]
  · intro v U S _ _ hcard
    simp [charge, show S.card ≠ 0 by omega, show S.card ≠ 1 by omega]

theorem step (hd : 6 ≤ D) (hu : D ≤ 14) (hq : rows D ≤ p) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (X U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l : ℝ := 2 / (2 - s)
    let B := denseBathRootCost (denseBathRootPair hp hs hs₁)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      CheckerboardPlan.adjusted (charge D K X B l) K (ENNReal.ofReal (premium D) ^ l) v U S := by
  intro l B
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁.le).1.le
  have hr := premium_ge_one hd hu
  have hr' : 1 ≤ ENNReal.ofReal (premium D) ^ l := by
    rw [← ENNReal.one_rpow l]
    exact ENNReal.rpow_le_rpow (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr) hl
  unfold CheckerboardPlan.adjusted
  by_cases h₀ : S.card = 0
  · have hR : 1 ≤ if v ∈ K then ENNReal.ofReal (premium D) ^ l else 1 := by
      split <;> first | exact hr' | exact le_rfl
    apply Filter.Eventually.mono _ (fun r h ↦ le_trans h (le_mul_of_one_le_right' hR))
    by_cases hx : v ∈ X
    · exact Filter.Eventually.of_forall fun r ↦ by simp [charge, h₀, hx]
    simpa only [charge, h₀, ite_true, ite_eq_right hx, B] using
      (denseBath_rootStep_ae (G := G) (by omega : D ≠ 0) hp H K y a X U v hv hx hs hs₁)
  by_cases hvK : v ∉ K
  · filter_upwards [traced_step hd hu hq hp H K y a X U v hv hvK S hS
      (Nat.pos_of_ne_zero h₀) hs hs₁.le] with r h
    rw [charge, ite_eq_right h₀, ite_eq_right hvK, ite_eq_right hvK, mul_one]
    split
    next he => rwa [ite_eq_left he] at h
    next he => rwa [ite_eq_right he] at h
  have hlegs : 5 < D ^ S.card :=
    lt_of_lt_of_le (show 5 < D ^ 1 by rw [pow_one]; omega) (Nat.pow_le_pow_right (by omega) (by omega))
  filter_upwards [RowPair.step_ae (rows_ge_two D) hq (by omega : D ≠ 0)
    H K y a X U v hv S hS hlegs hs hs₁.le] with r h
  refine h.trans ?_
  have hm := not_not.mp hvK
  obtain ⟨ha, hf, hc⟩ := costs hd hu
  rw [charge, ite_eq_right h₀, ite_eq_left hm, ite_eq_left hm]
  split
  next h₁ =>
    rw [h₁, pow_one, ← ENNReal.mul_rpow_of_nonneg _ _ hl,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (zero_le_one.trans ha)
        (zero_le_one.trans hf)) (zero_le_one.trans hc))]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (selected_price hd hu)) hl
  next h₁ =>
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hl, ← ENNReal.ofReal_mul (zero_le_one.trans hc)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (multi_price hd hu ?_)) hl
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < D) (by omega : 2 ≤ S.card) :
      D ^ 2 ≤ D ^ S.card)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- The two-price deletion estimate on the actual torus. The support
and the target may wind around the torus, and the prefix is arbitrary. -/
theorem cavity (hd : 6 ≤ D) (hu : D ≤ 14) (hq : rows D ≤ p) (hp : 1 < p) (S X H K : Finset TV) (y : H → Fin p) (a : K → Fin p)
    (r : TV) (hr : r ∈ S) (hrX : r ∉ X)
    (hS : ((Γ).induce (S : Set TV)).Connected)
    (hK : ∀ x ∈ K, ∀ v ∈ K, ¬(Γ).Adj x v)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    letI : DecidableEq TV := LinearOrder.toDecidableEq
    let W := closedSupportNeighborhood Γ S
    let b := supportBoundaryCount Γ S
    let l := 2 / (2 - s)
    let B := denseBathRootCost (denseBathRootPair hp hs hs₁)
    let A := ENNReal.ofReal (single D) ^ l
    let F := ENNReal.ofReal (extra D) ^ l
    let C := ENNReal.ofReal (base D) ^ l
    let R := ENNReal.ofReal (premium D) ^ l
    (∫⁻ z, bornSupportExteriorDensity H y S z *
      bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) (2 * s * l) l z
        ∂gaussianGraphLaw Γ D p) ≤
      B * (A * F) ^ 4 *
        (A ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) * F ^ ((S \ K).filter fun x ↦ supportDegree Γ S x ≤ 1).card *
          C ^ (S.card + b) * R ^ (W ∩ K).card) := by
  intro W b l B A F C R
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁.le).1.le
  refine CheckerboardPlan.weighted_bound (by omega : D ≠ 0) hp S X H K y a r hr hS
    (2 * s * l) l (charge D K X B l) B A F C R (by simp [charge, hrX]) (charges hd hu hK B hl) ?_
  intro v U hv T hT
  exact step hd hu hq hp H K y a X U v hv T hT hs hs₁

end PEPSProofs.ReadoutBorn.CheckerboardProfile

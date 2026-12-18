import PEPSProofs.DenseBathGamma
import PEPSProofs.DenseBathSpin
import PEPSProofs.DenseBathTilt
import PEPSProofs.DenseBathBoxCount
import PEPSProofs.DenseBathCavity

/-! Combining the bath-site packing estimate with the actual spin and
cavity factors gives the area, perimeter and seam weights. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Keep any certified lower bound q on the physical dimension. -/
def denseBathPackedArea (rule : DenseBathSpinRule) (d k s : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (-s / (2 * k ^ 2)) * rule.bulk d ^ (s / 2) * rule.cavity q (d ^ 2) s

/-- Only the excess of the one-leg cost over the two-leg cost enters
the boundary term. The box argument uses c = 1. -/
def denseBathPackedEdge (rule : DenseBathSpinRule) (d s c : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (s * c / 2) * d ^ (-s / 2) * rule.edge d ^ (s / 4) *
    rule.cavity q d s ^ (1 / 2 : ℝ) * rule.cavity q (d ^ 2) s ^ (1 / 2 : ℝ)

def denseBathPackedInflation (rule : DenseBathSpinRule) (d s : ℝ) (q : ℕ) : ℝ :=
  rule.seam d ^ s * rule.cavity q d s ^ (12 : ℕ)

theorem denseBath_packedInflation_ge_one (rule : DenseBathSpinRule) {q : ℕ} (hq : 2 ≤ q) {d s : ℝ}
    (hd : (rule.order : ℝ) < d) (hs : 0 ≤ s) : 1 ≤ denseBathPackedInflation rule d s q := by
  have h5 : (5 : ℝ) ≤ rule.order := by exact_mod_cast rule.five_le
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (rule.bounds (show 0 < d by linarith)).2.2 hs)
    (one_le_pow₀ (rule.one_le_cavity hq hd hs))

/-- Once the number of bath sites is bounded from below, the second
moment and cavity factors give exactly the paper's contour weights. -/
theorem denseBath_support_weight_of_packing (rule : DenseBathSpinRule) {d k c L s : ℝ} {n b m : ℕ}
    {q : ℕ} (hq : 2 ≤ q) (hd : (rule.order : ℝ) < d) (hL : 0 ≤ L) (hs : 0 ≤ s) (hBath : (n : ℝ) / k ^ 2 - c * b ≤ m) :
    (8 * (((1 / (q : ℝ)) ^ m * d⁻¹ ^ b) *
      (rule.edge d ^ ((b : ℝ) / 2) * rule.seam d ^ (2 * (n : ℝ) / L) * rule.bulk d ^ n))) ^ (s / 2) *
      ((rule.cavity q d s / rule.cavity q (d ^ 2) s) ^ ((b : ℝ) / 2 + 4 + 12 * (n : ℝ) / L) *
        rule.cavity q (d ^ 2) s ^ (n + b)) ≤
      ((8 : ℝ) ^ (s / 2) * rule.cavity q d s ^ (4 : ℕ)) *
      (denseBathPackedInflation rule d s q ^ ((n : ℝ) / L) * denseBathPackedArea rule d k s q ^ n * denseBathPackedEdge rule d s c q ^ b) := by
  have h5 : (5 : ℝ) ≤ rule.order := by exact_mod_cast rule.five_le
  have hd₀ : 0 < d := by linarith
  have hd₂ : (rule.order : ℝ) < d ^ 2 := by nlinarith
  obtain ⟨hk₂, hk₁, hk₀⟩ := rule.bounds hd₀
  have hK := zero_lt_one.trans_le hk₁
  have hK₂ := zero_lt_one.trans_le hk₂
  have hK₀ := zero_lt_one.trans_le hk₀
  have hC := zero_lt_one.trans_le (rule.one_le_cavity hq hd hs)
  have hC₂ := zero_lt_one.trans_le (rule.one_le_cavity hq hd₂ hs)
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  dsimp only [denseBathPackedInflation, denseBathPackedArea, denseBathPackedEdge]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_div (by positivity) (by positivity)]
    | rw [Real.log_inv]
    | rw [Real.log_one]
  have hLog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hGain := mul_le_mul_of_nonneg_left hBath (show 0 ≤ s / 2 * Real.log q by positivity)
  have hLoss := mul_nonneg (show 0 ≤ 4 + 12 * (n : ℝ) / L by positivity)
    (Real.log_nonneg (rule.one_le_cavity hq hd₂ hs))
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev] at hGain hLoss ⊢
  ring_nf at hGain hLoss ⊢
  linarith only [hGain, hLoss]

/-- Both holes use the same majorant. Only its power 1/l enters
the final support bound, including when the root is unbounded. -/
theorem denseBath_combine_of_power {M s l x y : ℝ} {V W B R : ℝ≥0∞}
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hl : 0 < l) (hV : V ≤ B) (hW : W ≤ B)
    (hc : B ^ (1 / l) = R * ENNReal.ofReal x) (hw : M ^ (s / 2) * x ≤ y) :
    ENNReal.ofReal M ^ (s / 2) * V ^ (1 / (2 * l)) * W ^ (1 / (2 * l)) ≤
      R * ENNReal.ofReal y := by
  have hHalf : 0 ≤ 1 / (2 * l) := by positivity
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hV hHalf))
    (ENNReal.rpow_le_rpow hW hHalf)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw))
  rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hHalf hHalf,
    show 1 / (2 * l) + 1 / (2 * l) = 1 / l by ring, hc, ENNReal.ofReal_mul (Real.rpow_nonneg hM _),
    ← ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
  ac_rfl

/-- Combining the two deletion estimates takes the (1/l) power of
their common coefficient. Only the root retains an extended-real factor. -/
theorem denseBath_support_weight_combine (rule : DenseBathSpinRule) {d k c L s l : ℝ} {n b m : ℕ} {root Bv Bw : ℝ≥0∞}
    {q : ℕ} (hq : 2 ≤ q) (hd : (rule.order : ℝ) < d) (hL : 0 ≤ L) (hs : 0 ≤ s) (hl : 0 < l) (hBath : (n : ℝ) / k ^ 2 - c * b ≤ m) :
    let M : ℝ := 8 * (((1 / (q : ℝ)) ^ m * d⁻¹ ^ b) *
      (rule.edge d ^ ((b : ℝ) / 2) * rule.seam d ^ (2 * (n : ℝ) / L) * rule.bulk d ^ n))
    let e : ℝ := (b : ℝ) / 2 + 4 + 12 * (n : ℝ) / L
    let C₁ := rule.cavity q d s / rule.cavity q (d ^ 2) s
    let C₂ := rule.cavity q (d ^ 2) s
    let A := root * ((ENNReal.ofReal C₁ ^ l) ^ e * (ENNReal.ofReal C₂ ^ l) ^ (n + b))
    Bv ≤ A → Bw ≤ A →
    ENNReal.ofReal M ^ (s / 2) * Bv ^ (1 / (2 * l)) * Bw ^ (1 / (2 * l)) ≤
      root ^ (1 / l) *
        ENNReal.ofReal (((8 : ℝ) ^ (s / 2) * rule.cavity q d s ^ (4 : ℕ)) *
          (denseBathPackedInflation rule d s q ^ ((n : ℝ) / L) * denseBathPackedArea rule d k s q ^ n * denseBathPackedEdge rule d s c q ^ b)) := by
  intro M e C₁ C₂ A hV hW
  have h5 : (5 : ℝ) ≤ rule.order := by exact_mod_cast rule.five_le
  have hd₀ : 0 < d := by linarith
  have hd₂ : (rule.order : ℝ) < d ^ 2 := by nlinarith
  obtain ⟨hk₂, hk₁, hk₀⟩ := rule.bounds hd₀
  have hK := zero_lt_one.trans_le hk₁
  have hK₂ := zero_lt_one.trans_le hk₂
  have hK₀ := zero_lt_one.trans_le hk₀
  have hC₁ : 0 ≤ C₁ := div_nonneg (zero_le_one.trans (rule.one_le_cavity hq hd hs))
    (zero_le_one.trans (rule.one_le_cavity hq hd₂ hs))
  have hC₂ : 0 ≤ C₂ := zero_le_one.trans (rule.one_le_cavity hq hd₂ hs)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hInv : 0 ≤ 1 / l := by positivity
  have hCast (x : ℝ≥0∞) (t : ℝ) : ((x ^ l) ^ t) ^ (1 / l) = x ^ t := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    field_simp [hl.ne']
  have hCancel : A ^ (1 / l) = root ^ (1 / l) * (ENNReal.ofReal C₁ ^ e * ENNReal.ofReal C₂ ^ (n + b)) := by
    dsimp only [A]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hInv, ENNReal.mul_rpow_of_nonneg _ _ hInv,
      hCast, ← ENNReal.rpow_natCast (ENNReal.ofReal C₂ ^ l), hCast, ENNReal.rpow_natCast]
  refine denseBath_combine_of_power hM hs hl hV hW ?_
    (denseBath_support_weight_of_packing rule hq hd hL hs hBath)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  rw [hCancel, ENNReal.ofReal_mul (Real.rpow_nonneg hC₁ _),
    ← ENNReal.ofReal_rpow_of_nonneg hC₁ he, ENNReal.ofReal_pow hC₂]

/-- An area lower bound for the traced vertices of every support, with
an allowance proportional to the number of edges leaving the support. -/
def DenseBathPacking {L : ℕ} [NeZero L] [Fact (1 < L)] (k c : ℝ)
    (K : Finset (TorusVertex L L)) : Prop :=
  ∀ S : Finset (TorusVertex L L),
    (S.card : ℝ) / k ^ 2 - c * supportBoundaryCount (torusGraph L L) S ≤ (S \ K).card

section Torus

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
variable {D p : ℕ} {k c : ℝ}

/-- The actual fractional Born support moment has the explicit dense
contour weight once its two localized deletion integrals are bounded. -/
theorem denseBath_fractionalSupportWeight_of_deletion (rule : DenseBathSpinRule)
    {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (hD : rule.order < D)
    (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p)
    (hBath : DenseBathPacking k c K)
    (U S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports (torusGraph L L) U v w) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (root : ℝ≥0∞) :
    let G := torusGraph L L
    let n := S.card
    let b := supportBoundaryCount G S
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    let B (u : TorusVertex L L) :=
      letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
      let W := closedSupportNeighborhood G S
      ∫⁻ z, E z * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
        (Finset.univ \ W) (2 * s * l) l z ∂μ
    let e : ℝ := (b : ℝ) / 2 + 4 + 12 * (n : ℝ) / L
    let C₁ := rule.cavity q D s / rule.cavity q ((D : ℝ) ^ 2) s
    let C₂ := rule.cavity q ((D : ℝ) ^ 2) s
    let A := root * ((ENNReal.ofReal C₁ ^ l) ^ e * (ENNReal.ofReal C₂ ^ l) ^ (n + b))
    B v ≤ A → B w ≤ A →
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      root ^ (1 / l) * ENNReal.ofReal (((8 : ℝ) ^ (s / 2) * rule.cavity q D s ^ (4 : ℕ)) *
        (denseBathPackedInflation rule D s q ^ ((n : ℝ) / L) * denseBathPackedArea rule D k s q ^ n * denseBathPackedEdge rule D s c q ^ b)) := by
  intro G n b l μ E B e C₁ C₂ A hV hW
  have hPacking := hBath S
  have hL : 0 ≤ (L : ℝ) := by positivity
  have hl : 0 < l := by
    dsimp only [l]
    exact div_pos (by norm_num) (by linarith)
  have hOrd := rule.five_le
  have hD' : (rule.order : ℝ) < D := by exact_mod_cast hD
  have hSpin := denseBath_bornDefectSupportTerm_fractional_lintegral_le rule hq hqp (by omega : 0 < D) (fun _ ↦ rule.five_le.trans_lt hD)
    H K y a U S v w hvw hv hS hs hs₁
  exact hSpin.trans (denseBath_support_weight_combine rule hq hD' hL hs.le hl hPacking hV hW)

end Torus

section TorusCavity

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
variable {D p : ℕ} {k c : ℝ}

/-- The actual connecting support contribution, with the localized
deletion moments discharged for arbitrary bath profiles and Born prefixes. -/
theorem denseBath_fractionalSupportWeight (rule : DenseBathSpinRule)
    {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (hD : rule.order < D) (hp : 1 < p)
    (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p)
    (hBath : DenseBathPacking k c K)
    (U S : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    (hS : S ∈ crossRatioSupports (torusGraph L L) U v w) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let G := torusGraph L L
    let n := S.card
    let b := supportBoundaryCount G S
    let l := 2 / (2 - s)
    let root := denseBathRootCost (denseBathRootPair hp hs.le hs₁)
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      root ^ (1 / l) * ENNReal.ofReal (((8 : ℝ) ^ (s / 2) * rule.cavity q D s ^ (4 : ℕ)) *
        (denseBathPackedInflation rule D s q ^ ((n : ℝ) / L) * denseBathPackedArea rule D k s q ^ n * denseBathPackedEdge rule D s c q ^ b)) := by
  intro G n b l root
  obtain ⟨hvS, hwS, _, _⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hConn := bornSupportConnected_of_crossRatioSupports hS
  have hvN : v ∉ insert w U := by simp [hvw, hv]
  have hwN : w ∉ insert v U := by simp [hvw.symm, hw]
  have hV := denseBath_cavity_lintegral_le rule hq hqp hD hp S (insert v U) H K y a w hwS hwN hConn hs.le hs₁
  have hW := denseBath_cavity_lintegral_le rule hq hqp hD hp S (insert w U) H K y a v hvS hvN hConn hs.le hs₁
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ d (torusGraph L L) _ S) hDec
  dsimp only at hV hW
  rw [← hBoundary] at hV hW
  exact denseBath_fractionalSupportWeight_of_deletion rule hq hqp hD H K y a hBath U S v w
    hvw hv hS hs hs₁ root hV hW

end TorusCavity

section Tail

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private theorem denseBath_dist_lt_supportCard (S : Finset (TorusVertex L L)) {v w : TorusVertex L L}
    (hv : v ∈ S) (hw : w ∈ S) (hConn : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    (torusGraph L L).dist v w < S.card := by
  obtain ⟨p, hp, _⟩ := (hConn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).exists_path_of_dist
  have hDist := (torusGraph L L).dist_le
    (p.map (SimpleGraph.Embedding.induce (G := torusGraph L L) (S : Set (TorusVertex L L))).toHom)
  rw [SimpleGraph.Walk.length_map] at hDist
  have hLen := hp.length_lt
  change p.length < Fintype.card ↥S at hLen
  rw [Fintype.card_coe] at hLen
  exact hDist.trans_lt hLen

private theorem denseBath_support_sum_le_rooted {v : TorusVertex L L} (A : Finset (Finset (TorusVertex L L)))
    (hRoot : ∀ S ∈ A, v ∈ S ∧ ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (f : Finset (TorusVertex L L) → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∑ S ∈ A, f S ≤ ∑ n ∈ A.image Finset.card, ∑ S : RootedTorusSupport v n, f S.val := by
  classical
  have hMap (S : Finset (TorusVertex L L)) (hS : S ∈ A) :
      S.card ∈ A.image Finset.card := Finset.mem_image_of_mem _ hS
  rw [← Finset.sum_fiberwise_of_maps_to hMap f]
  apply Finset.sum_le_sum
  intro n _
  let B := A.filter (fun S ↦ S.card = n)
  let e (S : B) : RootedTorusSupport v n :=
    let h := Finset.mem_filter.mp S.property
    ⟨S.val, (hRoot _ h.1).1, h.2, (hRoot _ h.1).2⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun T : RootedTorusSupport v n ↦ T.val) h)
  change ∑ S ∈ B, f S ≤ _
  rw [← Finset.sum_coe_sort B f]
  calc
    _ = ∑ S ∈ Finset.univ.image e, f S.val := by
      symm
      exact Finset.sum_image (fun a _ b _ h ↦ he h)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun S _ _ ↦ hf S.val)

private theorem denseBath_torusSupportWeight_small [Fact (2 < L)]
    {L₀ : ℕ} (hL : L < L₀) (A : Finset (Finset (TorusVertex L L)))
    {H x t : ℝ} (hH : 1 ≤ H) (hx : 0 < x) (ht : 0 ≤ t) :
    ∑ S ∈ A, H ^ ((S.card : ℝ) / L) * x ^ S.card *
      t ^ supportBoundaryCount (torusGraph L L) S ≤
      (2 : ℝ) ^ (L₀ ^ 2) * (H * max 1 x * (max 1 t) ^ 4) ^ (L₀ ^ 2) := by
  have hF : Fintype.card (TorusVertex L L) = L ^ 2 := by
    simp [TorusVertex, ZMod.card, pow_two]
  have hL₂ : L ^ 2 ≤ L₀ ^ 2 := Nat.pow_le_pow_left hL.le _
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hPoint (S : Finset (TorusVertex L L)) :
      H ^ ((S.card : ℝ) / L) * x ^ S.card * t ^ supportBoundaryCount (torusGraph L L) S ≤
        (H * max 1 x * (max 1 t) ^ 4) ^ (L₀ ^ 2) := by
    have hN : S.card ≤ L₀ ^ 2 := (Finset.card_le_univ S).trans (hF.le.trans hL₂)
    have hRatio : (S.card : ℝ) / L ≤ ((L₀ ^ 2 : ℕ) : ℝ) := by
      refine (div_le_self (by positivity : (0 : ℝ) ≤ S.card) hL₁).trans ?_
      exact_mod_cast hN
    have hHn : H ^ ((S.card : ℝ) / L) ≤ H ^ (L₀ ^ 2 : ℕ) :=
      (Real.rpow_le_rpow_of_exponent_le hH hRatio).trans_eq (Real.rpow_natCast _ _)
    have hxN : x ^ S.card ≤ (max 1 x) ^ (L₀ ^ 2) :=
      (pow_le_pow_left₀ hx.le (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hN)
    have hb : supportBoundaryCount (torusGraph L L) S ≤ 4 * (L₀ ^ 2) := by
      have h := supportBoundaryCount_add_twice_internal (torusGraph L L) S
      refine (Nat.le_add_right _ _).trans (h.le.trans ?_)
      calc
        _ = ∑ _ ∈ S, (4 : ℕ) := Finset.sum_congr rfl fun v _ ↦ torus_degree_four v
        _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left 4 hN
    have htN : t ^ supportBoundaryCount (torusGraph L L) S ≤ ((max 1 t) ^ 4) ^ (L₀ ^ 2) := by
      rw [← pow_mul]
      exact (pow_le_pow_left₀ ht (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hb)
    calc
      _ ≤ (H ^ (L₀ ^ 2 : ℕ) * (max 1 x) ^ (L₀ ^ 2)) * ((max 1 t) ^ 4) ^ (L₀ ^ 2) :=
        mul_le_mul (mul_le_mul hHn hxN (by positivity) (pow_nonneg (zero_le_one.trans hH) _))
          htN (by positivity)
          (mul_nonneg (pow_nonneg (zero_le_one.trans hH) _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
      _ = _ := by rw [← mul_pow, ← mul_pow]
  have hCard : A.card ≤ 2 ^ (L₀ ^ 2) := by
    refine (Finset.card_le_univ A).trans ?_
    rw [Fintype.card_finset, hF]
    exact Nat.pow_le_pow_right (by decide) hL₂
  calc
    _ ≤ ∑ S ∈ A, (H * max 1 x * (max 1 t) ^ 4) ^ (L₀ ^ 2) := Finset.sum_le_sum fun S _ ↦ hPoint S
    _ = (A.card : ℝ) * (H * max 1 x * (max 1 t) ^ 4) ^ (L₀ ^ 2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by
      have hH₀ := zero_le_one.trans hH
      positivity)

end Tail

open TNLean.PEPS (torusGraph_connected)

/-- The large-torus tail needed to sum the two-hole expansion. -/
def DenseBathTail (x t H ρ : ℝ) : Prop :=
  ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ)
        (sizes : Finset ℕ),
      L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
      ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
        H ^ ((n : ℝ) / L) * x ^ n * t ^ supportBoundaryCount (torusGraph L L) S.val ≤ C * ρ ^ R

/-- The contour weight sum for the two-hole expansion, uniform also on the
bounded set of torus sizes below the large-torus seam cutoff. -/
theorem denseBath_crossRatioSupport_weight_sum {x t H ρ : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (hH : 1 ≤ H) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (tail : DenseBathTail x t H ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (U : Finset (TorusVertex L L)) (v w : TorusVertex L L),
        ∑ S ∈ crossRatioSupports (torusGraph L L) U v w,
          H ^ ((S.card : ℝ) / L) * x ^ S.card * t ^ supportBoundaryCount (torusGraph L L) S ≤
        C * ρ ^ (torusGraph L L).dist v w := by
  obtain ⟨L₀, C, hC, hTail⟩ := tail
  let M := L₀ ^ 2
  let Csmall := ((2 : ℝ) ^ M * (H * max 1 x * (max 1 t) ^ 4) ^ M) / ρ ^ M
  have hCsmall : 0 ≤ Csmall := by
    have hH₀ := zero_le_one.trans hH
    have hx₀ := zero_le_one.trans (le_max_left 1 x)
    dsimp only [Csmall]
    positivity
  refine ⟨C + Csmall, add_pos_of_pos_of_nonneg hC hCsmall, ?_⟩
  intro L _ _ _ U v w
  let G := torusGraph L L
  let R := G.dist v w
  let A := crossRatioSupports G U v w
  let f (S : Finset (TorusVertex L L)) :=
    H ^ ((S.card : ℝ) / L) * x ^ S.card * t ^ supportBoundaryCount G S
  change ∑ S ∈ A, f S ≤ _
  by_cases hL : L₀ ≤ L
  · have hA (S : Finset (TorusVertex L L)) (hS : S ∈ A) :
        v ∈ S ∧ (G.induce (S : Set (TorusVertex L L))).Connected :=
      ⟨((mem_crossRatioSupports U v w S).mp hS).1, bornSupportConnected_of_crossRatioSupports hS⟩
    have hSizes (n : ℕ) (hn : n ∈ A.image Finset.card) : R ≤ n := by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
      have hw := ((mem_crossRatioSupports U v w S).mp hS).2.1
      exact (denseBath_dist_lt_supportCard S (hA S hS).1 hw (hA S hS).2).le
    calc
      _ ≤ ∑ n ∈ A.image Finset.card, ∑ S : RootedTorusSupport v n, f S.val :=
        denseBath_support_sum_le_rooted A hA f (fun _ ↦ by dsimp only [f]; positivity)
      _ ≤ C * ρ ^ R := by
        have h := hTail L v R (A.image Finset.card) hL hSizes
        refine le_trans ?_ h
        apply Finset.sum_le_sum
        intro n _
        apply Finset.sum_le_sum
        intro S _
        dsimp only [f]
        rw [S.property.2.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCsmall) (by positivity)
  · have hSize : Fintype.card (TorusVertex L L) = L ^ 2 := by
      simp [TorusVertex, ZMod.card, pow_two]
    have hDist : R ≤ M := by
      obtain ⟨path, hp, he⟩ := (torusGraph_connected.preconnected v w).exists_path_of_dist
      have h := hp.length_lt
      rw [he, hSize] at h
      exact h.le.trans (Nat.pow_le_pow_left (le_of_not_ge hL) _)
    calc
      _ ≤ (2 : ℝ) ^ M * (H * max 1 x * (max 1 t) ^ 4) ^ M :=
        denseBath_torusSupportWeight_small (lt_of_not_ge hL) A hH hx ht
      _ = Csmall * ρ ^ M := by
        dsimp only [Csmall]
        exact (div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')).symm
      _ ≤ Csmall * ρ ^ R := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁ hDist) hCsmall
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

/-- A common interface for the box and independent-set packing estimates. -/
structure DenseBathRate (rule : DenseBathSpinRule) (D : ℕ) (k c s ρ : ℝ) (q : ℕ) : Prop where
  frac : 0 < s
  frac_lt : s < 1
  rate : 0 < ρ
  rate_lt : ρ < 1
  area : 0 < denseBathPackedArea rule D k s q
  edge : 0 ≤ denseBathPackedEdge rule D s c q
  tail : DenseBathTail (denseBathPackedArea rule D k s q) (denseBathPackedEdge rule D s c q) (denseBathPackedInflation rule D s q) ρ

/-- Sum a per-support estimate with arbitrary area, perimeter and seam
weights. The admissible target profiles are fixed before choosing the torus. -/
theorem denseBath_fractional_decay_of_support {D p : ℕ} {s ρ x t H₀ pref0 : ℝ}
    (P : ∀ L : ℕ, [NeZero L] → [Fact (1 < L)] → [Fact (2 < L)] →
      Finset (TorusVertex L L) → Prop)
    (hD : D ≠ 0) (hp : 1 < p) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hx : 0 < x) (ht : 0 ≤ t)
    (hH : 1 ≤ H₀) (tail : DenseBathTail x t H₀ ρ) (hPref0 : 0 ≤ pref0)
    (bound : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
        (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
      P L K → ∀ (U S : Finset (TorusVertex L L)) (v w : TorusVertex L L),
        v ≠ w → v ∉ U → w ∉ U → S ∈ crossRatioSupports (torusGraph L L) U v w →
          let G := torusGraph L L
          let l := 2 / (2 - s)
          (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
            ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
            denseBathRootCost (denseBathRootPair hp hs₀.le hs₁) ^ (1 / l) *
              ENNReal.ofReal (pref0 * (H₀ ^ ((S.card : ℝ) / L) * x ^ S.card *
                t ^ supportBoundaryCount G S))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        P L K →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
            (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * ρ ^ G.dist v w := by
  let l := 2 / (2 - s)
  have hl : 0 < l := by dsimp only [l]; exact div_pos (by norm_num) (by linarith)
  let pair := denseBathRootPair hp hs₀.le hs₁
  let root := denseBathRootCost pair ^ (1 / l)
  let pref := root.toReal * pref0
  have hRoot : root < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) (denseBath_rootCost_lt_top pair).ne
  have hPref : 0 ≤ pref := mul_nonneg ENNReal.toReal_nonneg hPref0
  obtain ⟨C, hC, hTail⟩ := denseBath_crossRatioSupport_weight_sum hx ht hH hρ hρ₁.le tail
  refine ⟨pref * C + 1, by positivity, ?_⟩
  intro L _ _ _ H K y a hBath U v w hvw hv hw G ν Q
  let f (S : Finset (TorusVertex L L)) :=
    H₀ ^ ((S.card : ℝ) / L) * x ^ S.card * t ^ supportBoundaryCount G S
  let M := fun S z ↦ |bornDefectSupportTerm (G := G) (D := D) K a U S v w z| ^ s
  have hF (S : Finset (TorusVertex L L)) : 0 ≤ f S := by
    have hH₀ := zero_le_one.trans hH
    dsimp only [f]
    positivity
  have hMom (S : Finset (TorusVertex L L)) (hS : S ∈ crossRatioSupports G U v w) :
      Integrable (M S) ν ∧ (∫ z, M S z ∂ν) ≤ pref * f S := by
    have hBound : (∫⁻ z, ENNReal.ofReal (M S z) ∂ν) ≤ root * ENNReal.ofReal (pref0 * f S) :=
      bound L H K y a hBath U S v w hvw hv hw hS
    have hFin : root * ENNReal.ofReal (pref0 * f S) < ⊤ := ENNReal.mul_lt_top hRoot ENNReal.ofReal_lt_top
    have hNonneg : 0 ≤ᵐ[ν] M S := ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s
    have hMeas : Measurable (M S) := ((continuous_abs.measurable.comp
      (measurable_bornDefectSupportTerm K a U S v w)).pow_const s)
    have hInt : Integrable (M S) ν := ⟨hMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hBound.trans_lt hFin)⟩
    have hReal := ENNReal.toReal_mono hFin.ne hBound
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hPref0 (hF S)),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)] at hReal
    exact ⟨hInt, hReal.trans_eq (by dsimp only [pref]; ring)⟩
  obtain ⟨hInt, hSum⟩ := bornDefectCrossRatio_fractional_le_supportSum
    hD hp H K y a U v w hvw hv hw hs₀ hs₁.le (fun S hS ↦ (hMom S hS).1)
  refine ⟨hInt, hSum.trans ?_⟩
  calc
    _ ≤ ∑ S ∈ crossRatioSupports G U v w, pref * f S := Finset.sum_le_sum fun S hS ↦ (hMom S hS).2
    _ = pref * ∑ S ∈ crossRatioSupports G U v w, f S := (Finset.mul_sum _ _ _).symm
    _ ≤ pref * (C * ρ ^ G.dist v w) := mul_le_mul_of_nonneg_left (hTail L U v w) hPref
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Only the geometric packing and the scalar contour estimate depend on
the measurement profile. The Gaussian and Born-tilt bounds are common. -/
theorem denseBath_fractional_decay_of_packing {rule : DenseBathSpinRule}
    {D p q : ℕ} {k c s ρ : ℝ}
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : rule.order < D) (rate : DenseBathRate rule D k c s ρ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        DenseBathPacking k c K →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
            (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * ρ ^ G.dist v w := by
  have hp : 1 < p := hq.trans hqp
  have hD' : (rule.order : ℝ) < D := by exact_mod_cast hD
  obtain ⟨hs₀, hs₁, hρ, hρ₁, hx, ht, tail⟩ := rate
  refine denseBath_fractional_decay_of_support (fun _ _ _ _ K ↦ DenseBathPacking k c K)
    (pref0 := (8 : ℝ) ^ (s / 2) * rule.cavity q D s ^ (4 : ℕ))
    (by omega) hp hs₀ hs₁ hρ hρ₁ hx ht (denseBath_packedInflation_ge_one rule hq hD' hs₀.le)
    tail (by positivity) ?_
  intro L _ _ _ H K y a hBath U S v w hvw hv hw hS
  exact denseBath_fractionalSupportWeight rule hq hqp hD hp H K y a hBath U S v w hvw hv hw hS hs₀ hs₁

private theorem denseBath_box_rate {D k : ℕ} (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    DenseBathRate .ordinary D k 1 (denseBathFraction D) (Real.exp (-1 / (128 * (k : ℝ) ^ 2))) 2 := by
  have h64 : 64 ≤ D := (le_max_left _ _).trans hD
  have h64' : (64 : ℝ) ≤ D := by exact_mod_cast h64
  obtain ⟨hs, hs₁, _⟩ := denseBath_fraction_spec h64
  have hs₀ : 0 < denseBathFraction D := by linarith only [hs]
  let s := denseBathFraction D
  have hD₈ : 8 < (D : ℝ) := by linarith
  have hC := zero_lt_one.trans_le (denseBath_cavity_one_le hD₈ hs₀.le)
  have hC₂ := denseBath_cavity_one_le (show 8 < (D : ℝ) ^ 2 by nlinarith) hs₀.le
  have h0 : (0 : ℝ) < D := by linarith
  have hK : 0 < denseBathSpin D := Finset.prod_pos fun _ _ ↦ by positivity
  have ht : 0 ≤ denseBathPackedEdge .ordinary D s 1 2 := by
    have := zero_lt_one.trans_le hC₂
    unfold denseBathPackedEdge
    simp only [DenseBathSpinRule.edge, DenseBathSpinRule.cavity]
    positivity
  have he : denseBathPackedEdge .ordinary D s 1 2 ≤ denseBathEdge D s := by
    simp only [denseBathPackedEdge, DenseBathSpinRule.edge, DenseBathSpinRule.cavity, denseBathEdge, mul_one, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hC₂ (by norm_num)) (by positivity)
  have hx : 0 < denseBathPackedArea .ordinary D k s 2 := by
    simpa only [denseBathPackedArea, DenseBathSpinRule.bulk, DenseBathSpinRule.cavity, denseBathArea, Nat.cast_ofNat] using
      (denseBath_area_pos (k := k) (s := s) h64')
  refine ⟨hs₀, hs₁, Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)), hx, ht, ?_⟩
  obtain ⟨L₀, C, hC', hTail⟩ := denseBath_weighted_rootedTorusSupportTail hk hD
  refine ⟨L₀, C, hC', fun L _ _ _ v R sizes hL hn ↦ le_trans ?_ (hTail L v R sizes hL hn)⟩
  refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun S _ ↦ ?_
  change denseBathInflation D s ^ _ * _ * _ ≤ _
  have hh := zero_le_one.trans (denseBath_inflation_ge_one hD₈ hs₀.le)
  have hx' : denseBathPackedArea .ordinary D k s 2 = denseBathArea D k s := by
    simp only [denseBathPackedArea, DenseBathSpinRule.bulk, DenseBathSpinRule.cavity, denseBathArea, Nat.cast_ofNat]
  rw [← hx']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht he _) (by positivity)

/-- Fractional cross-ratio decay for arbitrary dense measurement profiles,
with the exact `D ≥ max 64 (11 * k)` threshold and projected holes allowed. -/
theorem denseBath_bornDefectCrossRatio_fractional_decay {D p k : ℕ} (hp : 1 < p)
    (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    let s := denseBathFraction D
    let ρ := Real.exp (-1 / (128 * (k : ℝ) ^ 2))
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        (∀ a₀ : TorusVertex L L, ∃ i j : Fin k,
          (a₀.1 + (i.val : ZMod L), a₀.2 + (j.val : ZMod L)) ∉ K) →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
            (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * ρ ^ G.dist v w := by
  intro s ρ
  obtain ⟨C, hC, hf⟩ := denseBath_fractional_decay_of_packing (le_refl 2) hp
    (by have := (le_max_left _ _).trans hD; omega : 8 < D) (denseBath_box_rate hk hD)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ H K y a hBath
  apply hf L H K y a
  intro S
  have hBox := torus_bath_card_lower_bound S (Finset.univ \ K) hk (fun a₀ ↦ by
    obtain ⟨i, j, h⟩ := hBath a₀
    exact ⟨i, j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have hEq : S ∩ (Finset.univ \ K) = S \ K := by ext; simp
  simpa only [hEq, one_mul] using hBox

end PEPSProofs.ReadoutBorn

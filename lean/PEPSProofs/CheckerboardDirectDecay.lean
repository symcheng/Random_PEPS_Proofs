import PEPSProofs.CheckerboardDirectSupport
import PEPSProofs.CheckerboardLeafCount

/-! Spend the unused physical decay at leaves. For ten or more virtual
dimensions, the fourth-moment charges need no separate perimeter surcharge. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open scoped Topology

variable {D : ℕ}

abbrev scheme : CheckerboardWeighted := .ten

def gain (s : ℝ) := (1 / 2 : ℝ) ^ (s / 2) * premium ^ 3
def area (s : ℝ) := gain s ^ (1 / 2 : ℝ) * scheme.bulk ^ (s / 2) * base * premium⁻¹
def perimeter (D : ℕ) (s : ℝ) :=
  gain s ^ (-1 / 8 : ℝ) * (D : ℝ) ^ (-s / 2) * scheme.ratio ^ (s / 4) *
    (single * premium) ^ (1 / 2 : ℝ) * base
def inflation (s : ℝ) := scheme.seam ^ s * single ^ (2 : ℕ)
def prefactor (s : ℝ) := (42 : ℝ) ^ (s / 2) * (single * extra) ^ (4 : ℕ)

theorem spin : scheme.bulk = 2514 / 2500 ∧ scheme.ratio = 2619 / 2514 ∧ 1 ≤ scheme.seam := by
  have hb : scheme.bulk = 2514 / 2500 := by
    change ((2514 : ℕ) : ℝ) / 2500 = _
    norm_num
  have hr : scheme.ratio = 2619 / 2514 := by
    change ((2619 : ℕ) : ℝ) / ((2514 : ℕ) : ℝ) = _
    norm_num
  exact ⟨hb, hr, one_le_mul_of_one_le_of_one_le (by norm_num) scheme.prices.2⟩

theorem positive (hD : 10 ≤ D) (s : ℝ) :
    0 < gain s ∧ 0 < area s ∧ 0 < perimeter D s ∧ 0 < prefactor s := by
  have hd : 0 < D := by omega
  have ha := zero_lt_one.trans_le costs.1
  have hf := zero_lt_one.trans_le costs.2.1
  have hc := zero_lt_one.trans_le costs.2.2.1
  have hp := zero_lt_one.trans_le costs.2.2.2
  have hb := zero_lt_one.trans_le scheme.prices.1
  have hr := zero_lt_one.trans_le scheme.prices.2
  unfold area perimeter gain prefactor
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

set_option maxHeartbeats 600000 in
/-- The two vertex counts suffice. In particular no bound on e/b
is needed for this choice of one-leg prices. -/
theorem packing (hD : 10 ≤ D) {L n b m e z : ℕ} {s : ℝ}
    (hg : gain s ≤ 1) (hfraction : extra ^ 8 * gain s ^ 6 ≤ 1)
    (hpaid : 2 * z + 2 * n ≤ 6 * m + b) (hcount : 4 * n + 6 * e ≤ 8 * m + b) :
    componentPrice D L s n b m e z ≤
      prefactor s * (inflation s ^ ((n : ℝ) / L) * area s ^ n * perimeter D s ^ b) := by
  have ha := zero_lt_one.trans_le costs.1
  have hf := zero_lt_one.trans_le costs.2.1
  have hc := zero_lt_one.trans_le costs.2.2.1
  have hp := zero_lt_one.trans_le costs.2.2.2
  have hb := zero_lt_one.trans_le scheme.prices.1
  have hr := zero_lt_one.trans_le scheme.prices.2
  have he := zero_lt_one.trans_le spin.2.2
  have hd : 0 < D := by omega
  have hz : 2 * (z : ℝ) + 2 * n ≤ 6 * m + b := by exact_mod_cast hpaid
  have hpaid' := mul_le_mul_of_nonneg_right hz (Real.log_nonneg costs.2.2.2)
  have hpos := (positive hD s).1
  have hlog := Real.log_nonpos hpos.le hg
  have hfresh := Real.log_le_log (by positivity : 0 < extra ^ 8 * gain s ^ 6) hfraction
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one] at hfresh
  rw [gain, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow] at hlog hfresh
  have hn : 4 * (n : ℝ) + 6 * e ≤ 8 * m + b := by exact_mod_cast hcount
  have h := mul_le_mul_of_nonpos_right hn hlog
  have h' := mul_le_mul_of_nonneg_right hfresh (Nat.cast_nonneg e)
  dsimp only [componentPrice, ← show scheme = CheckerboardWeighted.ten from rfl,
    prefactor, inflation, area, perimeter, gain]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_inv]
  push_cast at h' ⊢
  simp only [div_eq_mul_inv] at h h' hpaid' ⊢
  ring_nf at h h' hpaid' ⊢
  linarith only [h, h', hpaid']

def areaCap : ℝ := 87032 / 100000
def perimeterCap : ℝ := 3877 / 10000

theorem caps_mix :
    ∃ i j : ℕ, 0 < i + j ∧ areaCap ^ (i + j) ≤ (344 / 1000) ^ i * (955 / 1000) ^ j ∧
      perimeterCap ^ (i + j) ≤ (6555 / 10000) ^ i * (46 / 125) ^ j := by
  exact ⟨1, 10, by norm_num [areaCap, perimeterCap]⟩

theorem gain_sq : gain 1 ^ (2 : ℕ) = 1 / 2 * premium ^ 6 := by
  rw [gain, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem area_lt : area 1 < areaCap := by
  have hg := (positive (le_refl 10) 1).1
  have hb := zero_le_one.trans scheme.prices.1
  apply lt_of_pow_lt_pow_left₀ 4 (by norm_num [areaCap] : 0 ≤ areaCap)
  rw [area, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hg.le,
    ← Real.rpow_mul_natCast hb, show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, gain_sq, spin.1]
  norm_num [areaCap, premium, base]

theorem perimeter_lt : perimeter 10 1 < perimeterCap := by
  have hg := (positive (le_refl 10) 1).1
  have hr := zero_le_one.trans scheme.prices.2
  have hu := mul_nonneg (zero_le_one.trans costs.1) (zero_le_one.trans costs.2.2.2)
  apply lt_of_pow_lt_pow_left₀ 16 (by norm_num [perimeterCap] : 0 ≤ perimeterCap)
  rw [perimeter, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hg.le, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (10 : ℕ)),
    ← Real.rpow_mul_natCast hr, ← Real.rpow_mul_natCast hu,
    show (-1 / 8 : ℝ) * (16 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
    show (-1 / 2 : ℝ) * (16 : ℕ) = -((8 : ℕ) : ℝ) by norm_num,
    show (1 / 4 : ℝ) * (16 : ℕ) = (4 : ℕ) by norm_num,
    show (1 / 2 : ℝ) * (16 : ℕ) = (8 : ℕ) by norm_num,
    Real.rpow_neg hg.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (10 : ℕ)),
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, gain_sq, spin.2.1]
  norm_num [perimeterCap, premium, single, base]

theorem perimeter_mono (hD : 10 ≤ D) {s : ℝ} (hs : 0 ≤ s) :
    perimeter D s ≤ perimeter 10 s := by
  have hg := (positive hD s).1
  have hr := zero_le_one.trans scheme.prices.2
  have ha := zero_le_one.trans costs.1
  have hc := zero_le_one.trans costs.2.2.1
  have hp := zero_le_one.trans costs.2.2.2
  unfold perimeter
  apply mul_le_mul_of_nonneg_right _ hc
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hD) (by linarith))
    (by positivity)

theorem endpoint : gain 1 < 1 ∧ extra ^ 8 * gain 1 ^ 6 < 1 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [gain_sq]
    norm_num [premium]
  rw [show 6 = 2 * 3 by rfl, pow_mul, gain_sq]
  norm_num [premium, extra]

/-- One fractional exponent works simultaneously for all D ≥ 10.
The root inverse moment must be evaluated at this exponent, not at 1. -/
theorem rate : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ gain s ≤ 1 ∧ extra ^ 8 * gain s ^ 6 ≤ 1 ∧
    area s ≤ areaCap ∧ (∀ D, 10 ≤ D → perimeter D s ≤ perimeterCap) ∧ 1 ≤ inflation s := by
  have hg : Continuous gain := by
    unfold gain
    fun_prop (disch := positivity)
  have hp (r : ℝ) : Continuous (fun s ↦ gain s ^ r) :=
    hg.rpow_const (fun s ↦ Or.inl (positive (le_refl 10) s).1.ne')
  have hb := Real.continuous_const_rpow (zero_lt_one.trans_le scheme.prices.1).ne'
  have hr := Real.continuous_const_rpow (zero_lt_one.trans_le scheme.prices.2).ne'
  have hd := Real.continuous_const_rpow (show ((10 : ℕ) : ℝ) ≠ 0 by norm_num)
  have ha : Continuous area :=
    (((hp _).mul (hb.comp (continuous_id.div_const 2))).mul continuous_const).mul continuous_const
  have ht : Continuous (perimeter 10) :=
    ((((hp _).mul (hd.comp (continuous_id.neg.div_const 2))).mul
      (hr.comp (continuous_id.div_const 4))).mul continuous_const).mul continuous_const
  have hf : Continuous (fun s ↦ extra ^ 8 * gain s ^ 6) := continuous_const.mul (hg.pow 6)
  have h : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 ∧ gain s < 1 ∧ extra ^ 8 * gain s ^ 6 < 1 ∧
      area s < areaCap ∧ perimeter 10 s < perimeterCap := by
    filter_upwards [eventually_mem_nhdsWithin, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually (gt_mem_nhds endpoint.1)).filter_mono nhdsWithin_le_nhds,
      (hf.continuousAt.eventually (gt_mem_nhds endpoint.2)).filter_mono nhdsWithin_le_nhds,
      (ha.continuousAt.eventually (gt_mem_nhds area_lt)).filter_mono nhdsWithin_le_nhds,
      (ht.continuousAt.eventually (gt_mem_nhds perimeter_lt)).filter_mono nhdsWithin_le_nhds]
      with s hu hs hg' hf' ha' ht' using ⟨hs, hu, hg', hf', ha', ht'⟩
  obtain ⟨s, hs, hs₁, hgs, hfs, has, hts⟩ := h.exists
  exact ⟨s, hs, hs₁, hgs.le, hfs.le, has.le, fun _ hD ↦ (perimeter_mono hD hs.le).trans hts.le,
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow spin.2.2 hs.le) (one_le_pow₀ costs.1)⟩

open TNLean.PEPS (TorusVertex torusGraph)
variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Bound the actual same-draw term by area and perimeter, uniformly
in the mask, the binary history, and the chosen connected component. -/
theorem support_decay (hD : 10 ≤ D) (H K : Finset TV) (y : H → Fin 2)
    (hHK : H ⊆ K) (hK : ∀ x ∈ K, ∀ z ∈ K, ¬(Γ).Adj x z)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K) (hf : v ∉ H)
    (r : TV) (hr : r ∈ S) (hrB : r ∉ B)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) (hg : gain s ≤ 1) (he : extra ^ 8 * gain s ^ 6 ≤ 1) :
    let l := 2 / (2 - s)
    (∫⁻ z, term H y B S v a s z ∂gaussianGraphLaw Γ D 2) ≤
      rootCost 2 s ^ (1 / l) * ENNReal.ofReal
        (prefactor s * (inflation s ^ ((S.card : ℝ) / L) *
          area s ^ S.card * perimeter D s ^ supportBoundaryCount Γ S)) := by
  intro l
  obtain ⟨hpaid, _, hcount⟩ := checkerboard_leafCount hK S
  refine (support hD H K y hHK hK B S v hv hvK hf r hr hrB hS a hs hs₁).trans ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (packing hD hg he hpaid hcount)) _

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
/-- The same exponent controls the resummed sharp contribution and its
true-history factor, for every admissible choice of the binary data. -/
theorem uniform :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ area s ≤ areaCap ∧ 1 ≤ inflation s ∧
      (∀ D, 10 ≤ D → perimeter D s ≤ perimeterCap) ∧
      ∀ (D : ℕ), 10 ≤ D → ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)],
      ∀ (H K : Finset (TorusVertex L L)) (y : H → Fin 2), H ⊆ K →
      (∀ x ∈ K, ∀ z ∈ K, ¬(torusGraph L L).Adj x z) →
      ∀ (B S : Finset (TorusVertex L L)) (v : TorusVertex L L),
      v ∈ S → v ∈ K → v ∉ H → ¬ S ⊆ B →
      ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected → ∀ a : Fin 2,
        (∫⁻ z, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows z) 0 (history H y)
            B S v a) ^ s * ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) ^
            (1 - s) ∂gaussianGraphLaw (torusGraph L L) D 2) ≤
          rootCost 2 s ^ (1 / (2 / (2 - s))) * ENNReal.ofReal
            (prefactor s * (inflation s ^ ((S.card : ℝ) / L) * area s ^ S.card *
              perimeter D s ^ supportBoundaryCount (torusGraph L L) S)) := by
  obtain ⟨s, hs, hs₁, hg, he, ha, ht, hi⟩ := rate
  refine ⟨s, hs, hs₁, ha, hi, ht, ?_⟩
  intro d hd n _ _ _ H K y hHK hK B S v hv hvK hf hout hS a
  obtain ⟨r, hr, hrB⟩ := Finset.not_subset.mp hout
  rw [← lintegral_congr_ae (term_eq (G := torusGraph n n) (by omega : d ≠ 0)
    H y B S v a hs.le hs₁.le)]
  exact support_decay hd H K y hHK hK B S v hv hvK hf r hr hrB hS a hs.le hs₁ hg he

end PEPSProofs.ReadoutBorn.CheckerboardDirect

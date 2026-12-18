import PEPSProofs.CheckerboardProfileCavity
import PEPSProofs.CheckerboardProfileActivity
import PEPSProofs.CheckerboardDenseRate

/-! Count the exterior edges at unmeasured leaves and spend their
additional physical decay on the selected one-leg prices. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

variable {D : ℕ}

def gain (D : ℕ) (s : ℝ) := (1 / (rows D : ℝ)) ^ (s / 2) * premium D ^ 3

def area (D : ℕ) (s : ℝ) :=
  gain D s ^ (1 / 2 : ℝ) * (bulk D) ^ (s / 2) * base D * (premium D)⁻¹

def perimeter (D : ℕ) (s : ℝ) :=
  gain D s ^ (-1 / 8 : ℝ) * (D : ℝ) ^ (-s / 2) * (ratio D) ^ (s / 4) *
    (single D * premium D) ^ (1 / 2 : ℝ) * base D * margin D

def inflation (D : ℕ) (s : ℝ) := (seam D) ^ s * (single D) ^ (2 : ℕ)

def prefactor (D : ℕ) (s : ℝ) := (8 : ℝ) ^ (s / 2) * ((single D) * (extra D)) ^ (4 : ℕ)

theorem weights_pos (hd : 6 ≤ D) (hu : D ≤ 14) (s : ℝ) :
    0 < gain D s ∧ 0 < area D s ∧ 0 < perimeter D s ∧ 0 < prefactor D s := by
  obtain ⟨ha₁, hf₁, hc₁⟩ := costs hd hu
  have ha := zero_lt_one.trans_le ha₁
  have hf := zero_lt_one.trans_le hf₁
  have hc := zero_lt_one.trans_le hc₁
  obtain ⟨hb, hr, _⟩ := spin_pos hd
  have hD : 0 < D := by omega
  have hq₀ : 0 < rows D := lt_of_lt_of_le (by decide) (rows_ge_two D)
  have hm := zero_lt_one.trans_le (margin_ge_one hd hu)
  have hp := zero_lt_one.trans_le (premium_ge_one hd hu)
  unfold area perimeter prefactor gain
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem inflation_ge_one (hd : 6 ≤ D) (hu : D ≤ 14) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ inflation D s := by
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (spin_pos hd).2.2 hs) (one_le_pow₀ (costs hd hu).1)

/-- Each leaf contributes three outward edges and a saving of
three quarters of an unmeasured site in the packing inequality. -/
theorem packing (hd : 6 ≤ D) (hu : D ≤ 14) {s L : ℝ} {m n b e z : ℕ} (hg : gain D s ≤ 1)
    (hfraction : extra D ^ 8 * gain D s ^ 6 ≤ margin D ^ 24)
    (hpaid : 2 * z + 2 * n ≤ 6 * m + b)
    (hleaves : 3 * e ≤ b) (hcount : 4 * n + 6 * e ≤ 8 * m + b) :
    (8 * (((1 / (rows D : ℝ)) ^ m * (D : ℝ)⁻¹ ^ b) *
      ((ratio D) ^ ((b : ℝ) / 2) * (seam D) ^ (2 * (n : ℝ) / L) * (bulk D) ^ n))) ^ (s / 2) *
      (((single D) * (extra D)) ^ (4 : ℕ) *
        ((single D) ^ ((b : ℝ) / 2 + 2 * (n : ℝ) / L) * (extra D) ^ e * (base D) ^ (n + b) * premium D ^ z)) ≤
      prefactor D s * (inflation D s ^ ((n : ℝ) / L) * area D s ^ n * perimeter D s ^ b) := by
  obtain ⟨ha₁, hf₁, hc₁⟩ := costs hd hu
  have ha := zero_lt_one.trans_le ha₁
  have hf := zero_lt_one.trans_le hf₁
  have hc := zero_lt_one.trans_le hc₁
  obtain ⟨hb, hr, he₁⟩ := spin_pos hd
  have he := zero_lt_one.trans_le he₁
  have hD : 0 < D := by omega
  have hq₀ : 0 < rows D := lt_of_lt_of_le (by decide) (rows_ge_two D)
  have hm₁ := margin_ge_one hd hu
  have hm := zero_lt_one.trans_le hm₁
  have hp := zero_lt_one.trans_le (premium_ge_one hd hu)
  have hz : 2 * (z : ℝ) + 2 * n ≤ 6 * m + b := by exact_mod_cast hpaid
  have hpaid' := mul_le_mul_of_nonneg_right hz (Real.log_nonneg (premium_ge_one hd hu))
  have hg₀ := (weights_pos hd hu s).1
  have hlog := Real.log_nonpos hg₀.le hg
  have hfresh := Real.log_le_log (by positivity) hfraction
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hfresh
  rw [gain, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_pow] at hlog hfresh
  have hL : 3 * (e : ℝ) ≤ b := by exact_mod_cast hleaves
  have hn : 4 * (n : ℝ) + 6 * e ≤ 8 * m + b := by exact_mod_cast hcount
  have h := mul_le_mul_of_nonpos_right hn hlog
  have h' := mul_le_mul_of_nonneg_right hfresh (Nat.cast_nonneg e)
  have h'' := mul_le_mul_of_nonneg_right hL (Real.log_nonneg hm₁)
  unfold prefactor inflation area perimeter gain
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_inv]
  push_cast at h' ⊢
  simp only [div_eq_mul_inv] at h h' h'' hpaid' ⊢
  ring_nf at h h' h'' hpaid' ⊢
  linarith only [h, h', h'', hpaid']

def deletion (D : ℕ) (root : ℝ≥0∞) (l e : ℝ) (m N z : ℕ) :=
  let A := ENNReal.ofReal (single D) ^ l
  let F := ENNReal.ofReal (extra D) ^ l
  let C := ENNReal.ofReal (base D) ^ l
  root * (A * F) ^ 4 * (A ^ e * F ^ m * C ^ N * (ENNReal.ofReal (premium D) ^ l) ^ z)

private theorem cancel (hd : 6 ≤ D) (hu : D ≤ 14) (root : ℝ≥0∞) {l e : ℝ} (hl : 0 < l) (he : 0 ≤ e) (m N z : ℕ) :
    deletion D root l e m N z ^ (1 / l) =
      root ^ (1 / l) * ENNReal.ofReal (((single D) * (extra D)) ^ (4 : ℕ) *
        ((single D) ^ e * (extra D) ^ m * (base D) ^ N * (premium D) ^ z)) := by
  have hInv : 0 ≤ 1 / l := by positivity
  have aux (x : ℝ≥0∞) (t : ℝ) : ((x ^ l) ^ t) ^ (1 / l) = x ^ t := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  have auxN (x : ℝ≥0∞) (k : ℕ) : ((x ^ l) ^ k) ^ (1 / l) = x ^ k := by
    rw [← ENNReal.rpow_natCast, aux, ENNReal.rpow_natCast]
  have ha := zero_le_one.trans (costs hd hu).1
  have hf := zero_le_one.trans (costs hd hu).2.1
  have hc := zero_le_one.trans (costs hd hu).2.2
  have hp := zero_le_one.trans (premium_ge_one hd hu)
  dsimp only [deletion]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hl.le, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    ENNReal.mul_rpow_of_nonneg _ _ hInv, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    ENNReal.mul_rpow_of_nonneg _ _ hInv, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    auxN, aux, auxN, auxN, auxN,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (mul_nonneg ha hf),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hf, ENNReal.ofReal_pow hc, ENNReal.ofReal_pow hp,
    ← ENNReal.ofReal_rpow_of_nonneg ha he, mul_assoc]

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

set_option maxHeartbeats 800000 in
/-- The support contribution under the original Born tilt. The two
hole integrals use opposite deletion roots and the same target set. -/
theorem support (hd : 6 ≤ D) (hu : D ≤ 14) (hq : rows D ≤ p) (hp : 1 < p) (H K : Finset TV) (y : H → Fin p) (a : K → Fin p)
    (hK : ∀ x ∈ K, ∀ z ∈ K, ¬(Γ).Adj x z)
    (U S : Finset TV) (v w : TV) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    (hS : S ∈ crossRatioSupports Γ U v w)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hg : gain D s ≤ 1)
    (hfraction : extra D ^ 8 * gain D s ^ 6 ≤ margin D ^ 24) :
    let l := 2 / (2 - s)
    let root := denseBathRootCost (denseBathRootPair hp hs.le hs₁)
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := Γ) (D := D) H y) ≤
      root ^ (1 / l) * ENNReal.ofReal (prefactor D s *
        (inflation D s ^ ((S.card : ℝ) / L) * area D s ^ S.card * perimeter D s ^ supportBoundaryCount Γ S)) := by
  intro l root
  obtain ⟨hvS, hwS, _, _⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hConn := bornSupportConnected_of_crossRatioSupports hS
  have hvN : v ∉ insert w U := by simp [hvw, hv]
  have hwN : w ∉ insert v U := by simp [hvw.symm, hw]
  have hV := cavity hd hu hq hp S (insert v U) H K y a w hwS hwN hConn hK hs.le hs₁
  have hW := cavity hd hu hq hp S (insert w U) H K y a v hvS hvN hConn hK hs.le hs₁
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TV ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq TV ↦ @supportBoundaryCount TV _ d Γ _ S) hDec
  have hDiff := congrArg (fun d : DecidableEq TV ↦ @SDiff.sdiff (Finset TV) (@Finset.instSDiff _ d) S K) hDec
  have hWcount := congrArg (fun d : DecidableEq TV ↦
    @Inter.inter (Finset TV) (@Finset.instInter _ d) (@closedSupportNeighborhood TV _ d Γ _ S) K) hDec
  dsimp only at hV hW
  rw [← hBoundary, ← hDiff, ← hWcount] at hV hW
  obtain ⟨hpaid, hleaves, hcount⟩ := checkerboard_leafCount hK S
  have hl : 0 < l := (denseBath_holder_bounds hs₁.le).1
  have hm := activity hd hq hp K a hK U S v w hvw hv hS
  have hspin := bornDefectSupportTerm_fractional_lintegral_le_of_activity
    (by omega : 0 < D) hp H K y a U S v w hS hs hs₁ hm
  obtain ⟨hb, hr, hseam⟩ := spin_pos hd
  have he := zero_lt_one.trans_le hseam
  refine hspin.trans (denseBath_combine_of_power (by positivity) hs.le hl hV hW
    (cancel hd hu root hl (by positivity) _ _ _) (packing hd hu hg hfraction hpaid hleaves hcount))

end PEPSProofs.ReadoutBorn.CheckerboardProfile

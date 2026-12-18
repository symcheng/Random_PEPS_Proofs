import PEPSProofs.BiasConstantLogTail
import PEPSProofs.CheckerboardAdaptiveRun
import PEPSProofs.CheckerboardSevenSupportGeometry
import PEPSProofs.DenseBathDecay
import PEPSProofs.CheckerboardProfileRate

/-! Exponential tails for the actual checkerboard ball, uniform in the torus size. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn
open SequentialSampling (normalizedMass finiteTV)
open BiasConstant (insertion crossRatio)

variable {L D p r : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H U S : Finset (TorusVertex L L)} {v : TorusVertex L L} {C β : ℝ}

def ballShellCost (β : ℝ) := 1 + ∑' d : ℕ, 4 * (d : ℝ) * Real.exp (-(β / 2)) ^ d

theorem ballShellCost_pos (β : ℝ) : 0 < ballShellCost β := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ ↦ by positivity)

theorem ball_shell_sum (hβ : 0 < β) (hs : ∀ w ∈ S, r < (TG).dist v w) :
    (∑ w ∈ S, Real.exp (-(β / 2)) ^ (TG).dist v w) ≤ ballShellCost β := by
  let q := Real.exp (-(β / 2))
  have hq : 0 < q := Real.exp_pos _
  have hq' : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hβ))
  have hsum : Summable (fun n : ℕ ↦ 4 * (n : ℝ) * q ^ n) := by
    simpa only [pow_one, ← mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq').mul_left 4
  let g := (TG).dist v
  let N := S.sup g + 1
  have hm : ∀ w ∈ S, g w ∈ Finset.range N := fun _ hw ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ ((hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans
    (le_add_of_nonneg_left zero_le_one))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  let T := S.filter fun w ↦ g w = n
  have hc : T.card ≤ 4 * n := by
    by_cases h : T.Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨hw', he⟩ := Finset.mem_filter.mp hw
      have hn : 0 < n := (Nat.zero_le _).trans_lt ((hs w hw').trans_eq he)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans
        (BiasConstant.sphere_card_le v hn)
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have he : (∑ w ∈ T, q ^ g w) = ∑ _w ∈ T, q ^ n :=
    Finset.sum_congr rfl fun _ hw ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hw).2
  refine he.trans_le ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem ball_shell_tail (hβ : 0 < β) (hC : 0 < C)
    (hs : ∀ w ∈ S, r < (TG).dist v w) :
    (∑ w ∈ S, C * Real.exp (-β * ((TG).dist v w : ℝ))) ≤
      C * ballShellCost β * Real.exp (-(β / 2)) ^ r := by
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ball_shell_sum hβ hs) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  rw [mul_assoc, ← pow_add, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have h : (r : ℝ) ≤ (TG).dist v w := by exact_mod_cast (hs w hw).le
  rw [Nat.cast_add]
  nlinarith

theorem mask_omitted (v : TV) (r : ℕ) :
    v ∈ checkerboardBallMask v r ∧
    ∀ w ∈ (checkerboardBallMask v r)ᶜ, r < (TG).dist v w := by
  rw [checkerboardBallMask]
  split
  · refine ⟨by simp [torusPrefixBall], fun w hw ↦ ?_⟩
    have hr := (show (TG).Connected from torusGraph_connected).preconnected v w
    have he : (r : ℕ∞) < (TG).edist v w := lt_of_not_ge fun h ↦
      (Finset.mem_compl.mp hw) (by simpa [torusPrefixBall] using h)
    rw [← hr.coe_dist_eq_edist] at he
    exact_mod_cast he
  simp

theorem ball_log_cost {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → Finset TV → ℝ} (v : TV) (r : ℕ)
    (hpos : ∀ᵐ z ∂ν, ∀ T, 0 < F z T) (hC : 0 < C) (hβ : 0 < β)
    (hdecay : ∀ (T : Finset TV) (w : TV), v ≠ w → v ∉ T → w ∉ T →
      Integrable (fun z ↦ Real.log (crossRatio (F z) T v w)) ν ∧
        (∫ z, |Real.log (crossRatio (F z) T v w)| ∂ν) ≤
          C * Real.exp (-β * ((TG).dist v w : ℝ))) :
    let E := fun z ↦ |Real.log (insertion (F z) v ((checkerboardBallMask v r).erase v)) -
      Real.log (insertion (F z) v (Finset.univ.erase v))|
    Integrable E ν ∧ (∫ z, E z ∂ν) ≤
      C * ballShellCost β * Real.exp (-(β / 2)) ^ r := by
  let M := checkerboardBallMask v r
  obtain ⟨hvM, hs⟩ := mask_omitted v r
  have hu : M.erase v ∪ Mᶜ = Finset.univ.erase v := by
    ext w
    by_cases hw : w = v
    · simp [hw, M, hvM]
    simp [hw]
    exact em _
  have hd : Disjoint Mᶜ (M.erase v) := Finset.disjoint_left.mpr fun _ h h' ↦
    (Finset.mem_compl.mp h) (Finset.mem_of_mem_erase h')
  have hi := BiasConstant.insertion_log_bound_of_cost hpos v
    (fun w ↦ C * Real.exp (-β * ((TG).dist v w : ℝ))) hdecay (M.erase v) Mᶜ
    (by simp) (by simp [M, hvM]) hd
  rw [hu] at hi
  exact ⟨hi.1.abs, hi.2.trans (ball_shell_tail hβ hC hs)⟩

def CheckerboardDecay (D p : ℕ) (C β : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
      (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
    (∀ u ∈ K, ∀ w ∈ K, ¬(torusGraph L L).Adj u w) →
    ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
      let G := torusGraph L L
      let ν := gaussianGraphBornTilt (G := G) (D := D) H y
      let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
      Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
        (∫ z, |Real.log (Q z)| ∂ν) ≤ C * Real.exp (-β * (G.dist v w : ℝ))

/-- The uniform all-p range and the additional rows certified by the
finite contour calculation. -/
def CheckerboardContourRange (D p : ℕ) : Prop :=
  13 ≤ D ∨ (6 ≤ D ∧ CheckerboardProfile.rows D ≤ p)

/-- The independent set bound applies to the actual measured prefix
including the next site, uniformly over all physical dimensions. -/
theorem checkerboardDecay_of_denseBath (hp : 1 < p) (hr : CheckerboardContourRange D p) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ CheckerboardDecay D p C β := by
  have hd : 6 ≤ D := by unfold CheckerboardContourRange at hr; omega
  by_cases hu : D ≤ 14
  · have hq : CheckerboardProfile.rows D ≤ p := by
      rcases hr with h | h
      · unfold CheckerboardProfile.rows
        split <;> omega
      exact h.2
    obtain ⟨s, ρ, hs, hs₁, hρ, hρ₁, hg, hm, tail⟩ := CheckerboardProfile.rate hd hu
    exact denseBath_profile_log_decay (fun L _ _ _ ↦ CheckerboardProfile.Independent L)
      (by omega : D ≠ 0) hp hs hs₁ hρ hρ₁
      (CheckerboardProfile.fractional_decay hd hu hq hp hs hs₁ hρ hρ₁ hg hm tail)
  have hq : checkerboardContourRows D ≤ p := by
    unfold checkerboardContourRows
    split <;> omega
  obtain ⟨s, ρ, rate⟩ := checkerboard_denseRate hd
  obtain ⟨C, β, hC, hβ, decay⟩ := denseBath_profile_log_decay
    (fun _ _ _ _ K ↦ DenseBathPacking (Real.sqrt 2) (1 / 8) K)
    (by omega : D ≠ 0) hp rate.frac rate.frac_lt rate.rate rate.rate_lt
    (denseBath_fractional_decay_of_packing (rule := .gauged)
      (checkerboardContourRows_ge_two D) hq hd rate)
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ H K y a hK
  exact decay L H K y a (checkerboard_densePacking hK)

end PEPSProofs.ReadoutBorn

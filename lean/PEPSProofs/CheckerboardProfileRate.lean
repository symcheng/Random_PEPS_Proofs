import PEPSProofs.CheckerboardProfileWeight
import PEPSProofs.CheckerboardInterpolation

/-! A strict rational contour test at the limiting exponent.
Continuity preserves both the contour margin and the physical saving. -/

open scoped Topology
open TNLean.PEPS (torusGraph TorusVertex)
open MeasureTheory

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

variable {D : ℕ}

def contour (D : ℕ) (s : ℝ) :=
  max (area D s / areaCap D) (perimeter D s / perimeterCap D)

theorem gain_sq (D : ℕ) : gain D 1 ^ (2 : ℕ) = (1 / (rows D : ℝ)) * premium D ^ 6 := by
  rw [gain, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem gain_lt (hd : 6 ≤ D) (hu : D ≤ 14) : gain D 1 < 1 := by
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [gain_sq, one_pow]
  exact (checked hd hu).2.2.2.2.1

theorem area_power (hd : 6 ≤ D) (hu : D ≤ 14) :
    area D 1 ^ (4 : ℕ) = (1 / (rows D : ℝ)) * premium D ^ 6 *
      (bulk D) ^ 2 * (base D) ^ 4 * (premium D)⁻¹ ^ 4 := by
  rw [area, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (weights_pos hd hu 1).1.le,
    ← Real.rpow_mul_natCast ((spin_pos hd).1.le),
    show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, gain_sq]

theorem perimeter_power (hd : 6 ≤ D) (hu : D ≤ 14) :
    perimeter D 1 ^ (16 : ℕ) =
      (1 / (rows D : ℝ) * premium D ^ 6)⁻¹ * ((D : ℝ) ^ 8)⁻¹ * (ratio D) ^ 4 *
        (single D * premium D) ^ 8 * (base D) ^ 16 * margin D ^ 16 := by
  rw [perimeter, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast (weights_pos hd hu 1).1.le, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ D),
    ← Real.rpow_mul_natCast ((spin_pos hd).2.1.le),
    ← Real.rpow_mul_natCast (mul_nonneg (zero_le_one.trans (costs hd hu).1)
      (zero_le_one.trans (premium_ge_one hd hu))),
    show (-1 / 8 : ℝ) * (16 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
    show (-1 / 2 : ℝ) * (16 : ℕ) = -((8 : ℕ) : ℝ) by norm_num,
    show (1 / 4 : ℝ) * (16 : ℕ) = (4 : ℕ) by norm_num,
    show (1 / 2 : ℝ) * (16 : ℕ) = (8 : ℕ) by norm_num,
    Real.rpow_neg (weights_pos hd hu 1).1.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ D),
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, gain_sq]

theorem contour_lt (hd : 6 ≤ D) (hu : D ≤ 14) : contour D 1 < 1 := by
  have hx := (checked hd hu).2.2.2.2.2.1
  have ht := (checked hd hu).2.2.2.2.2.2.1
  rw [contour, max_lt_iff, div_lt_one (caps_pos D).1, div_lt_one (caps_pos D).2]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 (caps_pos D).1.le
    rwa [area_power hd hu]
  apply lt_of_pow_lt_pow_left₀ 16 (caps_pos D).2.le
  rwa [perimeter_power hd hu]

private theorem continuous_gain (D : ℕ) : Continuous (gain D) := by
  have hq : 0 < rows D := lt_of_lt_of_le (by decide) (rows_ge_two D)
  unfold gain
  fun_prop (disch := positivity)

private theorem continuous_contour (hd : 6 ≤ D) (hu : D ≤ 14) : Continuous (contour D) := by
  have hg (p : ℝ) : Continuous (fun s ↦ gain D s ^ p) :=
    (continuous_gain D).rpow_const (fun s ↦ Or.inl (weights_pos hd hu s).1.ne')
  have hb := Real.continuous_const_rpow (spin_pos hd).1.ne'
  have hr := Real.continuous_const_rpow (spin_pos hd).2.1.ne'
  have hD := Real.continuous_const_rpow (show (D : ℝ) ≠ 0 by exact_mod_cast (by omega : D ≠ 0))
  have hx : Continuous (area D) :=
    (((hg _).mul (hb.comp (continuous_id.div_const 2))).mul continuous_const).mul continuous_const
  have ht : Continuous (perimeter D) :=
    (((((hg _).mul (hD.comp (continuous_id.neg.div_const 2))).mul
      (hr.comp (continuous_id.div_const 4))).mul continuous_const).mul continuous_const).mul continuous_const
  exact (hx.div_const (areaCap D)).max (ht.div_const (perimeterCap D))

/-- The limiting test is strict, so one fractional exponent
works for all admissible physical dimensions and side lengths. -/
theorem rate (hd : 6 ≤ D) (hu : D ≤ 14) : ∃ s ρ : ℝ, 0 < s ∧ s < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ gain D s ≤ 1 ∧
    extra D ^ 8 * gain D s ^ 6 ≤ margin D ^ 24 ∧
    DenseBathTail (area D s) (perimeter D s) (inflation D s) ρ := by
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_between
    (max_lt (by norm_num : (9999 : ℝ) / 10000 < 1) (contour_lt hd hu))
  have hz : extra D ^ 8 * gain D 1 ^ 6 < margin D ^ 24 := by
    rw [show 6 = 2 * 3 by rfl, pow_mul, gain_sq]
    exact (checked hd hu).2.2.2.2.2.2.2.2.1
  have hc : Continuous (fun s ↦ extra D ^ 8 * gain D s ^ 6) :=
    continuous_const.mul ((continuous_gain D).pow 6)
  have h : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 ∧ gain D s < 1 ∧
      extra D ^ 8 * gain D s ^ 6 < margin D ^ 24 ∧ contour D s < ρ := by
    filter_upwards [eventually_mem_nhdsWithin, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      ((continuous_gain D).continuousAt.eventually (gt_mem_nhds (gain_lt hd hu))).filter_mono nhdsWithin_le_nhds,
      (hc.continuousAt.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds,
      ((continuous_contour hd hu).continuousAt.eventually
        (gt_mem_nhds (lt_of_le_of_lt (le_max_right _ _) hρ))).filter_mono nhdsWithin_le_nhds]
      with s hs hp hg hm he using ⟨hp, hs, hg, hm, he⟩
  obtain ⟨s, hs, hs₁, hg, hm, hb⟩ := h.exists
  obtain ⟨_, hx, ht, _⟩ := weights_pos hd hu s
  have hρ₀ := (le_max_left _ _).trans_lt hρ
  refine ⟨s, ρ, hs, hs₁, lt_trans (by norm_num : (0 : ℝ) < 9999 / 10000) hρ₀, hρ₁, hg.le, hm.le, ?_⟩
  rw [contour, max_lt_iff] at hb
  exact mixed_tail_of_caps checkerboard_polygon_tight.1 checkerboard_polygon_tight.2 hx.le ht.le
    (inflation_ge_one hd hu hs.le) hρ₀ hρ₁
    ((div_lt_one (caps_pos D).1).mp (hb.1.trans hρ₁)).le
    ((div_lt_one (caps_pos D).2).mp (hb.2.trans hρ₁)).le (caps_mix hd hu)

def Independent (L : ℕ) [NeZero L] [Fact (1 < L)] (K : Finset (TorusVertex L L)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ¬(torusGraph L L).Adj x y

/-- The original history-dependent fractional estimate, at each certified
physical dimension and all larger ones. -/
theorem fractional_decay {p : ℕ} (hd : 6 ≤ D) (hu : D ≤ 14) (hq : rows D ≤ p) (hp : 1 < p) {s ρ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : gain D s ≤ 1)
    (hfraction : extra D ^ 8 * gain D s ^ 6 ≤ margin D ^ 24)
    (tail : DenseBathTail (area D s) (perimeter D s) (inflation D s) ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        Independent L K →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
            (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * ρ ^ G.dist v w := by
  obtain ⟨_, hx, ht, hc⟩ := weights_pos hd hu s
  refine denseBath_fractional_decay_of_support (fun L _ _ _ ↦ Independent L)
    (by omega : D ≠ 0) hp hs hs₁ hρ hρ₁ hx ht.le (inflation_ge_one hd hu hs.le) tail hc.le ?_
  intro L _ _ _ H K y a hK U S v w hvw hv hw hS
  exact support hd hu hq hp H K y a hK U S v w hvw hv hw hS hs hs₁ hg hfraction

end PEPSProofs.ReadoutBorn.CheckerboardProfile

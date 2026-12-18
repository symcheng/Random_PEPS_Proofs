import PEPSProofs.CheckerboardEightCenters

/-! Decompose both site probability laws and both polygon logarithms into
local terms, with each ring vertex counted once even along a winding support. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def qSite (c : Fin 2) : ℝ := if c = 0 then 7 / 10 else 19 / 40

def localSite (q : ℝ) (w : ReadoutEightWindow) : ℝ :=
  (readoutEightWindowOccupied w : ℝ) * Real.log q +
  (readoutEightWindowOuter w : ℝ) * Real.log (1 - q)

def localPolygon (u : ℝ) (w : ReadoutEightWindow) : ℝ :=
  (readoutEightWindowBoundary w : ℝ) * Real.log (739 / 2000) + (turn w : ℝ) / 32 * Real.log u -
  (readoutEightWindowOccupied w : ℝ) * Real.log (1 + u * (35118 / 1000000))

def localLaw (c : Fin 2) (w : ReadoutEightWindow) : ℝ :=
  (883175 / 10000000) * localSite (1 / 2) w +
  (268455 / 10000000) * localSite (qSite c) w +
  (5333746 / 10000000) * localPolygon (7 / 10) w +
  (3514624 / 10000000) * localPolygon (3 / 4) w

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem site_bias (he : 2 ∣ L) (phase : ZMod 2) (x : TV) :
    qSite (color he phase x) = bias he phase x := by
  cases h : checkerboardSevenBlack he phase x <;> simp [color, bias, qSite, h]

omit [Fact (2 < L)] in
theorem sum_localSite (S : Finset TV) (q : TV → ℝ)
    (hq : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ x, localSite (q x) (readoutEightTorusWord S x) = Real.log (siteMass Γ q S) := by
  have hp : 0 < ∏ x ∈ S, q x := Finset.prod_pos fun x _ ↦ (hq x).1
  have hr : 0 < ∏ x ∈ neighborhoodRing Γ S, (1 - q x) :=
    Finset.prod_pos fun x _ ↦ sub_pos.mpr (hq x).2
  rw [siteMass, Real.log_mul hp.ne' hr.ne', Real.log_prod (fun x _ ↦ (hq x).1.ne'),
    Real.log_prod (f := fun x ↦ 1 - q x) (fun x _ ↦ (sub_pos.mpr (hq x).2).ne'),
    ← Fintype.sum_ite_mem S, ← Fintype.sum_ite_mem (neighborhoodRing Γ S), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have ho := CheckerboardNine.color_zero S x
  simp only [localSite, readoutEightWindowOccupied, readoutEightWindowOuter, readoutEightTorusWord,
    readoutEight_torusWindowVertex_center, readoutEight_torusColor_eq_one_iff, ho]
  split_ifs <;> simp

theorem sum_localPolygon (S : Finset TV) (u : ℝ) :
    ∑ x, localPolygon u (readoutEightTorusWord S x) = polygonLog S u := by
  simp only [localPolygon, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, turns]
  rw [← Int.cast_sum, CheckerboardNine.sum_boundary, ← Int.cast_sum,
    CheckerboardNine.sum_occupied, polygonLog]
  push_cast
  ring

theorem sum_localLaw (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    ∑ x, localLaw (color he phase x) (readoutEightTorusWord S x) = lawLog he phase S := by
  have hf := sum_localSite S (fun _ ↦ 1 / 2) (by intro x; norm_num)
  have hc := sum_localSite S (bias he phase) (bias_bounds he phase)
  simp only [localLaw, site_bias, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hc,
    sum_localPolygon, lawLog]

end PEPSProofs.ReadoutBorn.CheckerboardEight

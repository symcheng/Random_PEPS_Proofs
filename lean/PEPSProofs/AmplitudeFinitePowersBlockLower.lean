import PEPSProofs.AmplitudeFinitePowersBlockPenalty

/-! A deterministic lower-tail inequality transfers purity estimates back from the normalized second moment. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

theorem half_exp {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.exp ((u - 1) - 2 * (u - 1) ^ 2) ≤ u := by
  let x := (u - 1) - 2 * (u - 1) ^ 2
  rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (by linarith : 0 ≤ u)
  rw [mul_comm u]
  refine le_trans ?_ h
  unfold x
  linarith only [mul_nonneg (sub_nonneg.mpr (by linarith : 1 ≤ 2 * u)) (sq_nonneg (u - 1))]

def loss {ι : Type*} (T : Finset ι) (u : ι → ℝ) :=
  (∑ i ∈ T, (u i - 1)) ^ 2 + 2 * (∑ i ∈ T, (u i - 1) ^ 2) + 1

theorem product_lower {ι : Type*} {T : Finset ι} {u : ι → ℝ} {r : ℝ}
    (hu : ∀ i ∈ T, 1 / 2 ≤ u i) (hr : loss T u ≤ r) :
    Real.exp (-r) ≤ ∏ i ∈ T, u i := by
  refine le_trans (b := ∏ i ∈ T, Real.exp ((u i - 1) - 2 * (u i - 1) ^ 2)) ?_
    (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ half_exp (hu i hi))
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Real.exp_le_exp]
  unfold loss at hr
  linarith only [hr, sq_nonneg ((∑ i ∈ T, (u i - 1)) + 1 / 2)]

def gain (r : ℝ) := 2 * Real.exp (2 * r)

theorem transfer_factor {p w r : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hw : Real.exp (-r) ≤ w) (z : ℝ) :
    p ≤ gain r * (z ^ 2 * p + (z - w) ^ 2) := by
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hw 2) hp
  have he : Real.exp (-r) ^ 2 = (Real.exp (2 * r))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [he] at hs
  unfold gain
  rw [mul_comm 2, mul_assoc, ← inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [hs, mul_nonneg hp (sq_nonneg (2 * z - w)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (z - w))]

open TNLean.PEPS (TorusVertex torusGraph)
open Domain ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S A : Finset (TorusVertex L L)} {v : TorusVertex L L}
variable {T : Finset (Finset (TorusVertex L L))} {k : ℕ}

def blockLoss (T : Finset (Finset TV)) (x : gaussianGraphSamples TG D 1) :=
  loss T (fun A ↦ unitZ A x)

omit [Fact (2 < L)] in
theorem blockLoss_mean (ht : SeparatedBlocks TG T) (hu : T.biUnion id ⊆ S) :
    Integrable (blockLoss T) (law L D) ∧ (∫ x, blockLoss T x ∂law L D) ≤
      3 * (∫ x, unitZ S x ^ 2 ∂law L D) + 1 := by
  obtain ⟨hi, hj, he, hf⟩ := block_variances (G := TG) (D := D) ht.1
  have hs : T.biUnion occupied ⊆ S.powerset := by
    intro U hU
    obtain ⟨A, ha, hx⟩ := Finset.mem_biUnion.mp hU
    exact Finset.mem_powerset.mpr fun _ h ↦ hu (Finset.mem_biUnion.mpr
      ⟨A, ha, Finset.mem_powerset.mp (Finset.mem_erase.mp hx).2 h⟩)
  have hm := weightSum_mono (G := TG) (D := D) hs
  unfold blockLoss loss
  have hsum : Integrable (fun x ↦ (∑ A ∈ T, (unitZ A x - 1)) ^ 2 +
      2 * ∑ A ∈ T, (unitZ A x - 1) ^ 2) (law L D) := hi.add (hj.const_mul 2)
  refine ⟨hsum.add (integrable_const _), ?_⟩
  rw [integral_add hsum (integrable_const _), integral_add hi (hj.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, he, hf, unit_parseval]
  linarith only [hm]

omit [Fact (2 < L)] in
theorem block_pointwise (ht : SeparatedBlocks TG T) (hc : ∀ A ∈ T, A.card ≤ k)
    {p r : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 < r) (S : Finset TV)
    (x : gaussianGraphSamples TG D 1) :
    p ≤ penalty T k x + blockLoss T x / r +
      gain r * (unitZ S x ^ 2 * p + (unitZ S x - unitZ (T.biUnion id) x) ^ 2) := by
  have h₁ := penalty_nonneg T k x
  have h₂ : 0 ≤ blockLoss T x / r := by unfold blockLoss loss; positivity
  have h₃ : 0 ≤ gain r * (unitZ S x ^ 2 * p + (unitZ S x - unitZ (T.biUnion id) x) ^ 2) := by
    unfold gain
    positivity
  by_cases he : penalty T k x < 1
  · by_cases hb : blockLoss T x ≤ r
    · have hw : Real.exp (-r) ≤ unitZ (T.biUnion id) x := by
        rw [ht.contract]
        exact product_lower (fun A ha ↦ half_of_penalty he ha (hc _ ha)) hb
      exact le_add_of_nonneg_of_le (add_nonneg h₁ h₂) (transfer_factor hp hu hw _)
    · have : 1 ≤ blockLoss T x / r := (one_le_div hr).mpr (le_of_not_ge hb)
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le h₁ (hu.trans this)) h₃
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (hu.trans (le_of_not_gt he)) h₂) h₃

theorem Domain.block_transfer (t : Domain L) (ht : SeparatedBlocks TG T)
    (hc : ∀ A ∈ T, A.card ≤ k) (hb : T.biUnion id ⊆ t.active) {r : ℝ} (hr : 0 < r) :
    let μ := law L D
    let Y := unitZ (G := TG) (D := D) t.active
    (∫ x, t.P D x ∂μ) ≤ T.card * penaltyCost k * (D : ℝ)⁻¹ ^ 8 +
      (3 * (∫ x, Y x ^ 2 ∂μ) + 1) / r + gain r *
        ((∫ x, Y x ^ 2 * t.P D x ∂μ) + ((∫ x, Y x ^ 2 ∂μ) -
          ∫ x, unitZ (T.biUnion id) x ^ 2 ∂μ)) := by
  intro μ Y
  obtain ⟨hi, hp⟩ := penalty_mean (D := D) t.root_inactive hb hc
  obtain ⟨hj, hq⟩ := blockLoss_mean (D := D) ht hb
  obtain ⟨hz, he⟩ := unit_projection (G := TG) (D := D) hb
  obtain ⟨hu, ha⟩ := t.purity (D := D)
  have hm : Integrable (fun x ↦ Y x ^ 2 * t.P D x) μ :=
    (unit_integrable _ _).mul_bdd hu.aestronglyMeasurable (c := 1)
      (ha.mono fun _ h ↦ (Real.norm_of_nonneg h.1).le.trans h.2)
  have hf : Integrable (fun x ↦ penalty T k x + blockLoss T x / r) μ := hi.add (hj.div_const r)
  have hg : Integrable (fun x ↦ Y x ^ 2 * t.P D x +
      (Y x - unitZ (T.biUnion id) x) ^ 2) μ := hm.add hz
  refine (integral_mono_ae hu (hf.add (hg.const_mul (gain r))) (ha.mono fun x h ↦
    block_pointwise ht hc h.1 h.2 hr t.active x)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hf (hg.const_mul _), integral_add hi (hj.div_const r), integral_div,
    integral_const_mul, integral_add hm hz, he]
  exact add_le_add (add_le_add hp (div_le_div_of_nonneg_right hq hr.le)) le_rfl

end PEPSProofs.AmplitudeFinitePowers

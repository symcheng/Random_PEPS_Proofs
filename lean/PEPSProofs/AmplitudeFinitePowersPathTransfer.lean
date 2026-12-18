import PEPSProofs.AmplitudeFinitePowersPathMoments

/-! Transfer the lower bound along the path from the fixed exterior to unweighted mean mixedness. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}
variable [NeZero D]

omit [NeZero D] in
theorem redraw_path_second (hd : Disjoint O S) (hi : I ⊆ S)
    (x : gaussianGraphSamples G D 1) :
    (∫ y, pathRatio O (O ∪ I) (redraw S (x, y)) ^ 2 ∂gaussianGraphLaw G D 1) =
      (∫ y, filled (gaussianGraphRows x) O I y ^ 2 ∂gaussianGraphLaw G D 1) / partition O x ^ 2 := by
  simp_rw [pathRatio, partition_away hd, partition_redraw hd hi, div_pow]
  rw [integral_div]

theorem redraw_second_mean (hd : Disjoint O S) (hi : I ⊆ S) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦
      (∫ y, filled (gaussianGraphRows x) O I y ^ 2 ∂μ) / partition O x ^ 2
    Integrable f μ ∧ (∫ x, pathRatio O (O ∪ I) x ^ 2 ∂μ) = ∫ x, f x ∂μ := by
  intro μ f
  let g := fun x : gaussianGraphSamples G D 1 ↦ pathRatio O (O ∪ I) x ^ 2
  have hp := redraw_law (G := G) (D := D) S
  have hm : Measurable g := (pathRatio_measurable _ _).pow_const _
  have hj : Integrable (g ∘ redraw S) (μ.prod μ) :=
    hp.integrable_comp_of_integrable (pathRatio_second (hd.mono_right hi))
  have hf : (fun x ↦ ∫ y, g (redraw S (x, y)) ∂μ) = f :=
    funext (redraw_path_second hd hi)
  rw [← hf]
  refine ⟨hj.integral_prod_left, ?_⟩
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable g ((μ.prod μ).map (redraw S)) from hm.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod (fun z ↦ g (redraw S z)) hj)

theorem Passage.weighted (h : Passage G O I v k) (hd : Disjoint O I) (hv : v ∉ O ∪ I)
    (hu : (D : ℝ)⁻¹ ≤ 1 / 2) :
    let μ := gaussianGraphLaw G D 1
    (3 ^ k : ℝ)⁻¹ ≤ ∫ x, pathRatio O (O ∪ I) x ^ 2 * (1 - cavityP (O ∪ I) v x) ∂μ := by
  intro μ
  have hs : Disjoint O (insert v I) := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_mono Finset.subset_union_left hv, hd⟩
  have hj := pathRatio_second (G := G) (D := D) hs
  rw [Finset.union_insert] at hj
  rw [← pathRatio_saving hv Finset.subset_union_left (pathRatio_second hd) hj, ← Finset.union_insert]
  obtain ⟨hi, he⟩ := redraw_second_mean (G := G) (D := D) hs (Finset.subset_insert v I)
  obtain ⟨hl, hf⟩ := redraw_second_mean (G := G) (D := D) hs (Finset.Subset.refl _)
  rw [he, hf, ← integral_const_mul, ← integral_sub (hi.const_mul 2) hl]
  refine le_trans (b := ∫ _ : gaussianGraphSamples G D 1, (3 ^ k : ℝ)⁻¹ ∂μ) (by simp)
    (integral_mono_ae (integrable_const _) ((hi.const_mul 2).sub hl) ?_)
  filter_upwards [partition_positive O] with x hx
  have hb := h.lower (gaussianGraphRows x) hs hu
  rw [pinMagnet_filled _ hs (Finset.notMem_mono Finset.subset_union_right hv)] at hb
  simp only [← mul_div_assoc, ← sub_div]
  rw [le_div_iff₀ (pow_pos hx 2), inv_mul_le_iff₀ (by positivity)]
  exact hb

theorem Passage.unweighted (h : Passage G O I v k) (hd : Disjoint O I) (hv : v ∉ O ∪ I)
    (hu : (D : ℝ)⁻¹ ≤ 1 / 2) :
    let μ := gaussianGraphLaw G D 1
    ((3 ^ k : ℝ)⁻¹) ^ 2 ≤ 24 ^ I.card * ∫ x, 1 - cavityP (O ∪ I) v x ∂μ := by
  intro μ
  let f := fun x : gaussianGraphSamples G D 1 ↦ pathRatio O (O ∪ I) x ^ 2
  let g := fun x : gaussianGraphSamples G D 1 ↦ 1 - cavityP (O ∪ I) v x
  obtain ⟨hi, hr⟩ := cavityP_split (G := G) (D := D) (O ∪ I) v
  have hg : Integrable g μ := (integrable_const _).sub hi
  have hs : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ^ 2 ≤ g x := by
    filter_upwards [hr] with x hx
    unfold g
    constructor <;> nlinarith [hx.1, hx.2]
  have hj : Integrable (fun x ↦ g x ^ 2) μ :=
    hg.mono' (by simp only [sq]; exact hg.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (hs.mono fun x hx ↦ (Real.norm_of_nonneg (sq_nonneg (g x))).le.trans hx.2)
  have hf : Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ 24 ^ I.card := by
    simpa only [f, ← pow_mul, show 2 * 2 = 4 from rfl] using pathRatio_fourth (G := G) (D := D) hd
  have he : (fun x ↦ f x * g x) =ᵐ[μ] fun x ↦ |f x * g x| :=
    hs.mono fun _ hx ↦ (abs_of_nonneg (mul_nonneg (sq_nonneg _) hx.1)).symm
  have hb := (h.weighted hd hv hu).trans ((integral_congr_ae he).trans_le (abs_pair_bound hf.1 hj).2)
  refine (Real.le_sqrt (by positivity) (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hb |>.trans ?_
  exact mul_le_mul hf.2 (integral_mono_ae hj hg (hs.mono fun _ hx ↦ hx.2))
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)

open Domain

theorem Domain.path_product {L : ℕ} [NeZero L] [Fact (1 < L)] (t : Domain L) (hd : 2 ≤ D) :
    ∃ m l : ℕ, m ≤ 2 * Nat.sqrt (t.size + 1) ∧ l ≤ m + 2 ∧
      ((3 ^ m : ℝ)⁻¹) ^ 2 ≤ 24 ^ l * ∫ x, 1 - t.P D x ∂law L D := by
  obtain ⟨O, I, m, he, hi, hm, hl, hp⟩ := t.passage
  have hv := t.root_inactive
  rw [← he] at hv
  have hu : (D : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by exact_mod_cast hd)
  refine ⟨m, I.card, hm, hl, ?_⟩
  have hb := hp.unweighted hi hv hu
  rw [he] at hb
  refine hb.trans_eq (congrArg (_ * ·) (integral_congr_ae ?_))
  filter_upwards [t.cavity (D := D)] with x hx
  rw [hx]

theorem path_lower {m l n : ℕ} {a : ℝ} (hm : m ≤ 2 * Nat.sqrt (n + 1)) (hl : l ≤ m + 2)
    (hb : ((3 ^ m : ℝ)⁻¹) ^ 2 ≤ 24 ^ l * a) :
    Real.exp (-(48 + 60 * (Nat.sqrt (n + 1) : ℝ))) ≤ a := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (by positivity)
  have h₃ : (3 : ℝ) ^ m ≤ Real.exp (m * 3) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 3]) _
  have h₂ : (24 : ℝ) ^ l ≤ Real.exp (l * 24) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 24]) _
  have hu := (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h₃) 2).trans
    (hb.trans (mul_le_mul_of_nonneg_right h₂ ha))
  rw [← Real.exp_neg, sq, ← Real.exp_add] at hu
  refine le_of_mul_le_mul_left (le_trans ?_ hu) (Real.exp_pos _)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hi : (m : ℝ) ≤ 2 * (Nat.sqrt (n + 1) : ℝ) := by exact_mod_cast hm
  have hj : (l : ℝ) ≤ m + 2 := by exact_mod_cast hl
  linarith

end PEPSProofs.AmplitudeFinitePowers

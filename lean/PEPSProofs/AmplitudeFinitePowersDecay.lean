import PEPSProofs.AmplitudeFinitePowersHigher

/-! Uniform finite moment bounds with a prescribed power of the inverse bond dimension. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

abbrev Draw (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (D : ℕ) :=
  gaussianGraphSamples (torusGraph L L) D 1

abbrev Observable (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (R : Type) :=
  (D : ℕ) → Draw L D → R

structure Decays (k : ℕ) (f : Observable L ℝ) : Prop where
  measurable : ∀ D : ℕ, [NeZero D] → AEStronglyMeasurable (f D) (gaussianGraphLaw (torusGraph L L) D 1)
  bound : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ D : ℕ, [NeZero D] →
    eLpNorm (f D) p (gaussianGraphLaw (torusGraph L L) D 1) ≤ C * ENNReal.ofReal ((D : ℝ)⁻¹ ^ k)

theorem patch_decays (A : Finset (TorusVertex L L)) :
    Decays (halfPerimeter A) (L := L) (fun _ x ↦ randomCoeff A x) := by
  constructor
  · intro D _
    simpa only [pow_one] using (randomCoeff_integrable_pow (G := torusGraph L L) (D := D) A 1).aestronglyMeasurable
  · intro p _ hp
    obtain ⟨C, hc, he⟩ := torus_finite_Lp p hp
    refine ⟨ENNReal.ofReal (C ^ A.card), ENNReal.ofReal_ne_top, fun D _ ↦ ?_⟩
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact he L D A

variable {f g : Observable L ℝ} {m n : ℕ}

theorem Decays.const (c : ℝ) : Decays (L := L) 0 (fun _ _ ↦ c) := by
  refine ⟨fun _ _ ↦ aestronglyMeasurable_const, ?_⟩
  intro p hp ht
  refine ⟨‖c‖ₑ, enorm_ne_top, fun D _ ↦ ?_⟩
  simp [eLpNorm_const' c (zero_lt_one.trans_le hp).ne' ht]

theorem Decays.zero (n : ℕ) : Decays (L := L) n (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ aestronglyMeasurable_const, ?_⟩
  exact fun _ _ _ ↦ ⟨0, ENNReal.zero_ne_top, fun _ _ ↦ by simp⟩

theorem Decays.weaken (hf : Decays n f) (hm : m ≤ n) : Decays m f := by
  refine ⟨hf.measurable, ?_⟩
  intro p hp ht
  obtain ⟨C, hc, he⟩ := hf.bound p hp ht
  refine ⟨C, hc, fun D _ ↦ (he D).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)) hm

theorem Decays.add (hf : Decays n f) (hg : Decays n g) :
    Decays n (fun D x ↦ f D x + g D x) := by
  refine ⟨fun D _ ↦ (hf.measurable D).add (hg.measurable D), ?_⟩
  intro p hp ht
  obtain ⟨C, hc, he⟩ := hf.bound p hp ht
  obtain ⟨B, hb, hd⟩ := hg.bound p hp ht
  refine ⟨C + B, ENNReal.add_ne_top.mpr ⟨hc, hb⟩, fun D _ ↦ ?_⟩
  rw [add_mul]
  exact (eLpNorm_add_le (f := f D) (g := g D) hp).trans (add_le_add (he D) (hd D))

theorem Decays.mul (hf : Decays m f) (hg : Decays n g) :
    Decays (m + n) (fun D x ↦ f D x * g D x) := by
  refine ⟨fun D _ ↦ (hf.measurable D).mul (hg.measurable D), ?_⟩
  intro p hp ht
  have hq : 1 ≤ 2 * p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  have ht' : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ht
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    constructor
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ← add_mul, ENNReal.HolderConjugate.inv_add_inv_eq_one, one_mul]
  obtain ⟨C, hc, he⟩ := hf.bound _ hq ht'
  obtain ⟨B, hb, hd⟩ := hg.bound _ hq ht'
  refine ⟨C * B, ENNReal.mul_ne_top hc hb, fun D _ ↦ ?_⟩
  rw [pow_add, ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 2 * p) (q := 2 * p)
    (hf.measurable D) (hg.measurable D)).trans (mul_le_mul' (he D) (hd D))

theorem Decays.sum {ι : Type*} {s : Finset ι} {F : ι → Observable L ℝ}
    (h : ∀ i ∈ s, Decays n (F i)) : Decays n (fun D x ↦ ∑ i ∈ s, F i D x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Decays.zero _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem Decays.prod {ι : Type*} {s : Finset ι} {F : ι → Observable L ℝ} {w : ι → ℕ}
    (h : ∀ i ∈ s, Decays (w i) (F i)) :
    Decays (∑ i ∈ s, w i) (fun D x ↦ ∏ i ∈ s, F i D x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact Decays.const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem Decays.pow (hf : Decays m f) (k : ℕ) :
    Decays (k * m) (fun D x ↦ f D x ^ k) := by
  induction k with
  | zero => simp only [zero_mul, pow_zero]; exact Decays.const _
  | succ k ih =>
    simp only [Nat.succ_mul, pow_succ]
    exact ih.mul hf

end PEPSProofs.AmplitudeFinitePowers

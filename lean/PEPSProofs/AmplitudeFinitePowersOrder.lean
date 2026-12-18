import PEPSProofs.AmplitudeFinitePowersDecay

/-! The degree marker controls the decay rate under products and evaluation at one. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
open Polynomial

variable {P Q : Observable L ℝ[X]}

/-- The same finite degree bound works for all D and all samples. -/
structure Marked (P : Observable L ℝ[X]) : Prop where
  degree : ∃ N, ∀ D x, (P D x).natDegree ≤ N
  decay : ∀ n, Decays n (fun D x ↦ (P D x).coeff n)

theorem Marked.monomial {f : Observable L ℝ} {n : ℕ} (h : Decays n f) :
    Marked (fun D x ↦ Polynomial.monomial n (f D x)) := by
  refine ⟨⟨n, fun _ _ ↦ natDegree_monomial_le _⟩, fun k ↦ ?_⟩
  by_cases hk : n = k
  · subst k
    simpa only [coeff_monomial, ite_true] using h
  · simp only [coeff_monomial, hk, ite_false]
    exact Decays.zero _

theorem Marked.const (c : ℝ) : Marked (L := L) (fun _ _ ↦ C c) := by
  exact Marked.monomial (Decays.const c)

theorem Marked.add (hp : Marked P) (hq : Marked Q) :
    Marked (fun D x ↦ P D x + Q D x) := by
  obtain ⟨m, hm⟩ := hp.degree
  obtain ⟨n, hn⟩ := hq.degree
  refine ⟨⟨max m n, fun D x ↦ (natDegree_add_le _ _).trans (max_le_max (hm D x) (hn D x))⟩, fun k ↦ ?_⟩
  simp only [coeff_add]
  exact (hp.decay k).add (hq.decay k)

theorem Marked.mul (hp : Marked P) (hq : Marked Q) :
    Marked (fun D x ↦ P D x * Q D x) := by
  obtain ⟨m, hm⟩ := hp.degree
  obtain ⟨n, hn⟩ := hq.degree
  refine ⟨⟨m + n, fun D x ↦ natDegree_mul_le.trans (Nat.add_le_add (hm D x) (hn D x))⟩, fun k ↦ ?_⟩
  simp only [coeff_mul]
  refine Decays.sum (F := fun (ij : ℕ × ℕ) D x ↦ (P D x).coeff ij.1 * (Q D x).coeff ij.2) ?_
  intro ij hij
  exact Finset.mem_antidiagonal.mp hij ▸ (hp.decay ij.1).mul (hq.decay ij.2)

theorem Marked.neg (hp : Marked P) : Marked (fun D x ↦ -P D x) := by
  simpa only [map_neg, map_one, neg_one_mul] using (Marked.const (-1)).mul hp

theorem Marked.pow (hp : Marked P) (n : ℕ) : Marked (fun D x ↦ P D x ^ n) := by
  induction n with
  | zero => simpa using Marked.const (L := L) 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hp

theorem Marked.comp (hp : Marked P) (q : ℝ[X]) : Marked (fun D x ↦ q.comp (P D x)) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [add_comp]
    exact hq.add hr
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    exact (Marked.const c).mul (hp.pow n)

theorem Marked.sum {ι : Type*} {s : Finset ι} {F : ι → Observable L ℝ[X]}
    (h : ∀ i ∈ s, Marked (F i)) : Marked (fun D x ↦ ∑ i ∈ s, F i D x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Marked.const (L := L) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem Marked.prod {ι : Type*} {s : Finset ι} {F : ι → Observable L ℝ[X]}
    (h : ∀ i ∈ s, Marked (F i)) : Marked (fun D x ↦ ∏ i ∈ s, F i D x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Marked.const (L := L) 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem Marked.evaluate (hp : Marked P) {h : ℕ}
    (hd : ∀ D x, X ^ h ∣ P D x) : Decays h (fun D x ↦ (P D x).eval 1) := by
  obtain ⟨N, hN⟩ := hp.degree
  have he (D : ℕ) (x : Draw L D) :
      (P D x).eval 1 = ∑ i ∈ Finset.range (N + 1), (P D x).coeff i := by
    simp only [eval_eq_sum_range' (Nat.lt_succ_of_le (hN D x)), one_pow, mul_one]
  simp_rw [he]
  refine Decays.sum (F := fun i D x ↦ (P D x).coeff i) ?_
  intro i _
  by_cases hi : h ≤ i
  · exact (hp.decay i).weaken hi
  · simp only [fun D x ↦ X_pow_dvd_iff.mp (hd D x) i (Nat.lt_of_not_ge hi)]
    exact Decays.zero _

theorem Decays.congr {f g : Observable L ℝ} {n : ℕ} (hf : Decays n f)
    (he : ∀ D : ℕ, [NeZero D] → f D =ᵐ[gaussianGraphLaw (torusGraph L L) D 1] g D) :
    Decays n g := by
  refine ⟨fun D _ ↦ (hf.measurable D).congr (he D), ?_⟩
  intro p hp ht
  obtain ⟨C, hc, hb⟩ := hf.bound p hp ht
  exact ⟨C, hc, fun D _ ↦ (eLpNorm_congr_ae (he D).symm).trans_le (hb D)⟩

end PEPSProofs.AmplitudeFinitePowers

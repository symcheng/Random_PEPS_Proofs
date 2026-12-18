import PEPSProofs.AmplitudeFinitePowersCharacters

/-! Resolve local crossing patterns while preserving signed estimates. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

def markedWeight (q : ℝ) (R B : Finset (Edge G)) (A : Finset V) :=
  ∏ e : Edge G, if e ∈ R then spinMark B e A else spinBond q e A

theorem mark_zero {R B : Finset (Edge G)} (hb : B ⊆ R) {A : Finset V}
    (h : R ∩ wickBoundaryEdges G A ≠ B) : markedWeight q R B A = 0 := by
  have hex : ∃ e ∈ R, ¬(e ∈ B ↔ e ∈ wickBoundaryEdges G A) := by
    by_contra! hn
    apply h
    ext e
    by_cases hr : e ∈ R
    · simp only [Finset.mem_inter, hr, true_and, hn e hr]
    · simp [hr, show e ∉ B from fun he ↦ hr (hb he)]
  obtain ⟨e, he, hf⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  simp [he, spinMark, hf]

theorem mark_restore (q : ℝ) (R : Finset (Edge G)) (A : Finset V) :
    let B := R ∩ wickBoundaryEdges G A
    (2 : ℝ) ^ R.card * q ^ B.card * markedWeight q R B A = q ^ supportBoundaryCount G A := by
  intro B
  rw [← bond_product, markedWeight]
  have hc (T : Finset (Edge G)) (r : ℝ) :
      r ^ T.card = ∏ e : Edge G, if e ∈ T then r else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  rw [hc R, hc B, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ R <;> by_cases ha : e ∈ wickBoundaryEdges G A <;>
    simp [B, he, ha, spinMark, spinBond]
  ring

def patterns (R : Finset (Edge G)) (e : Edge G) (k : ℕ) :=
  R.powerset.filter fun B ↦ e ∈ B ∧ k ≤ B.card

variable {v w : V} {R : Finset (Edge G)} {k : ℕ}

theorem mark_difference (h : G.Adj v w) (he : Edge.ofAdj h ∈ R)
    (hk : ∀ A, Edge.ofAdj h ∈ wickBoundaryEdges G A → k ≤ (R ∩ wickBoundaryEdges G A).card)
    (q : ℝ) (A : Finset V) :
    spinSign v A * q ^ supportBoundaryCount G A - spinSign w A * q ^ supportBoundaryCount G A =
      ∑ B ∈ patterns R (Edge.ofAdj h) k,
        2 * 2 ^ R.card * q ^ B.card * (spinSign v A * markedWeight q R B A) := by
  let T := R ∩ wickBoundaryEdges G A
  have hz (B : Finset (Edge G)) (hb : B ∈ patterns R (Edge.ofAdj h) k) (hn : B ≠ T) :
      markedWeight q R B A = 0 :=
    mark_zero (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1) (Ne.symm hn)
  have hc : Edge.ofAdj h ∈ wickBoundaryEdges G A ↔ ¬(v ∈ A ↔ w ∈ A) := by
    rcases Edge.ofAdj_endpoints h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [wickBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, hx, hy] <;> tauto
  by_cases ht : Edge.ofAdj h ∈ wickBoundaryEdges G A
  · have hm : T ∈ patterns R (Edge.ofAdj h) k := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, Finset.mem_inter.mpr ⟨he, ht⟩, hk A ht⟩
    rw [Finset.sum_eq_single_of_mem T hm (fun B hb hn ↦ by rw [hz B hb hn]; ring)]
    have es : spinSign w A = -spinSign v A := by
      have := hc.mp ht
      unfold spinSign
      split_ifs <;> norm_num <;> tauto
    rw [es, show 2 * 2 ^ R.card * q ^ T.card * (spinSign v A * markedWeight q R T A) =
      2 * spinSign v A * (2 ^ R.card * q ^ T.card * markedWeight q R T A) by ring,
      show 2 ^ R.card * q ^ T.card * markedWeight q R T A = _ from mark_restore q R A]
    ring
  · have hh := not_not.mp (mt hc.mpr ht)
    have hs : spinSign v A = spinSign w A := by simp only [spinSign, hh]
    rw [hs, sub_self]
    symm
    refine Finset.sum_eq_zero fun B hb ↦ ?_
    have hne : B ≠ T := fun heq ↦ ht (Finset.mem_inter.mp
      (heq ▸ (Finset.mem_filter.mp hb).2.1 : Edge.ofAdj h ∈ T)).2
    rw [hz B hb hne]
    ring

theorem pattern_bound (S : Finset V) (hq : 0 ≤ q) (hu : q ≤ 1 / 2)
    (e : Edge G) (B : Finset (Edge G)) (hb : B ∈ patterns R e k) (v : V) :
    |∑ A ∈ S.powerset, 2 * 2 ^ R.card * q ^ B.card * (spinSign v A * markedWeight q R B A)| ≤
      2 * 2 ^ R.card * q ^ k * magnet G q S v := by
  have h := dominated_bonds S hq hu R B Finset.univ _ (spin_character v)
  simp only [bond_product] at h
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * 2 ^ R.card * q ^ B.card)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq (by linarith)
    (Finset.mem_filter.mp hb).2.2) (by positivity)) h (abs_nonneg _) (by positivity)

theorem magnet_step (h : G.Adj v w) (he : Edge.ofAdj h ∈ R)
    (hk : ∀ A, Edge.ofAdj h ∈ wickBoundaryEdges G A → k ≤ (R ∩ wickBoundaryEdges G A).card)
    (S : Finset V) (hq : 0 ≤ q) (hu : q ≤ 1 / 2) :
    |magnet G q S v - magnet G q S w| ≤
      2 * (2 ^ R.card) ^ 2 * q ^ k * magnet G q S v := by
  have hf := magnet_nonneg (G := G) S v hq hu
  let T := patterns R (Edge.ofAdj h) k
  have hc : (T.card : ℝ) ≤ 2 ^ R.card := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset R)
  unfold magnet
  rw [← Finset.sum_sub_distrib]
  simp_rw [mark_difference h he hk q]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun B hb ↦ pattern_bound S hq hu (Edge.ofAdj h) B hb v)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  unfold magnet
  ring

end PEPSProofs.AmplitudeFinitePowers

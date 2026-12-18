import PEPSProofs.AmplitudeFinitePowersWeighted

/-! A short escape to an exterior pin gives a relative magnetization bound. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S : Finset (TorusVertex L L)} {v w : TorusVertex L L}

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem short_escape (hw : w ∉ S) (v : TV) :
    ∃ i j : ℕ, i ≤ Nat.sqrt S.card ∧ j ≤ Nat.sqrt S.card ∧
      (v.1 + i, v.2 + j) ∉ S := by
  have hl : S.card < L * L := by
    have hc := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ S)
      |>.mpr ⟨w, Finset.mem_univ _, hw⟩)
    simpa only [Finset.card_univ, Fintype.card_congr (rowMajorIndex L), Fintype.card_fin] using hc
  let k := Nat.sqrt S.card + 1
  have hk : k ≤ L := Nat.sqrt_lt.mpr hl
  by_contra! h
  let f : Fin k × Fin k → S := fun p ↦ ⟨_, h p.1 p.2 (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)⟩
  have hi (a b : Fin k) (he : (a.val : ZMod L) = b.val) : a = b := by
    apply Fin.ext
    have ha := congrArg (ZMod.val) he
    rwa [ZMod.val_natCast_of_lt (a.isLt.trans_le hk), ZMod.val_natCast_of_lt (b.isLt.trans_le hk)] at ha
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg Subtype.val hab
    exact Prod.ext (hi _ _ (add_left_cancel (congrArg Prod.fst he)))
      (hi _ _ (add_left_cancel (congrArg Prod.snd he)))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  exact (Nat.lt_succ_sqrt _).not_ge hc

omit [Fact (2 < L)] in
theorem exp_line (f : TV → ℝ) (a : ℝ)
    (hs : ∀ x y : TV, (TG).Adj x y → f y ≤ Real.exp a * f x)
    (p : ℕ → TV) (hp : ∀ i, (TG).Adj (p i) (p (i + 1))) (k : ℕ) :
    f (p k) ≤ Real.exp (k * a) * f (p 0) := by
  induction k with
  | zero => simp
  | succ i ih =>
    refine (hs _ _ (hp i)).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos a).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul, add_comm]

omit [Fact (2 < L)] in
theorem escape_bound (hw : w ∉ S) (v : TV) {a b : ℝ} (ha : 0 ≤ a) (f : TV → ℝ)
    (hf : 0 ≤ f v) (hb : ∀ x ∉ S, b ≤ f x)
    (hs : ∀ x y : TV, (TG).Adj x y → f y ≤ Real.exp a * f x) :
    b ≤ Real.exp (2 * (Nat.sqrt S.card : ℝ) * a) * f v := by
  obtain ⟨i, j, hi, hj, he⟩ := short_escape hw v
  have h1 : f (v.1 + i, v.2) ≤ Real.exp (i * a) * f v := by
    simpa using exp_line f a hs (fun n ↦ (v.1 + n, v.2)) (fun n ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        torusGraph_adj_right (v.1 + (n : ZMod L)) v.2) i
  have h2 : f (v.1 + i, v.2 + j) ≤ Real.exp (j * a) * f (v.1 + i, v.2) := by
    simpa using exp_line f a hs (fun n ↦ (v.1 + i, v.2 + n)) (fun n ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        torusGraph_adj_up (v.1 + (i : ZMod L)) (v.2 + (n : ZMod L))) j
  refine (hb _ he).trans (h2.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_))
  rw [← mul_assoc, ← Real.exp_add, ← add_mul, two_mul]
  gcongr

variable {D : ℕ}

omit [Fact (2 < L)] in
theorem exterior_energy (hw : w ∉ S) :
    energy TG D S.powerset = magnet TG (D : ℝ)⁻¹ S w := by
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  have hn : w ∉ A := fun h ↦ hw (Finset.mem_powerset.mp ha h)
  simp [spinSign, hn]

theorem short_magnet (hw : w ∉ S) (v : TV) (hu : (D : ℝ)⁻¹ ≤ 1 / 2) :
    energy TG D S.powerset ≤
      Real.exp (48 + 2 * (Nat.sqrt S.card : ℝ) * stepCost (D : ℝ)⁻¹) *
        magnet TG (D : ℝ)⁻¹ S v := by
  have hq : 0 ≤ (D : ℝ)⁻¹ := by positivity
  have hm := magnet_nonneg (G := TG) S v hq hu
  have hp (x : TV) (hx : x ∉ S) := (exterior_energy (D := D) hx).le
  by_cases hL : 7 ≤ L
  · refine (escape_bound hw v (by unfold stepCost; positivity) _ hm hp
      (torus_step hL hq hu S)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by norm_num))) hm
  refine (escape_bound hw v (by norm_num : (0 : ℝ) ≤ 4) _ hm hp (coarse_step hq hu S)).trans ?_
  have hc := S.card_le_univ
  rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin] at hc
  have hs : Nat.sqrt S.card < 7 :=
    Nat.sqrt_lt.mpr ((hc.trans (Nat.mul_le_mul (by omega : L ≤ 6) (by omega : L ≤ 6))).trans_lt
      (by decide))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_le_of_nonneg ?_ ?_)) hm
  · have ht : (Nat.sqrt S.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : Nat.sqrt S.card ≤ 6)
    linarith
  · unfold stepCost
    positivity

def escapeCost (n D : ℕ) := 49 + ((n : ℝ) + 1) * stepCost 1 ^ 2 * (D : ℝ)⁻¹ ^ 8

theorem escape_cost_le {m n : ℕ} (hm : m ≤ n + 1) (D : ℕ) :
    48 + 2 * (Nat.sqrt m : ℝ) * stepCost (D : ℝ)⁻¹ ≤ escapeCost n D := by
  have hs : (Nat.sqrt m : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Nat.sqrt_le' m).trans hm
  have ht : stepCost (D : ℝ)⁻¹ ^ 2 = stepCost 1 ^ 2 * (D : ℝ)⁻¹ ^ 8 := by
    unfold stepCost
    rw [mul_pow, ← pow_mul ((D : ℝ)⁻¹), one_pow, mul_one]
  refine le_trans (b := 49 + (Nat.sqrt m : ℝ) ^ 2 * stepCost (D : ℝ)⁻¹ ^ 2) ?_ ?_
  · linarith only [sq_nonneg (1 - (Nat.sqrt m : ℝ) * stepCost (D : ℝ)⁻¹)]
  · unfold escapeCost
    rw [ht, mul_assoc ((n : ℝ) + 1)]
    gcongr

omit [Fact (2 < L)] in
theorem Domain.relative_magnet (t : Domain L) (hd : 2 ≤ D) :
    Real.exp (-escapeCost t.size D) * energy TG D t.active.powerset ≤
      magnet TG (D : ℝ)⁻¹ (insert t.root t.active) t.root := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨w, hw⟩ := t.punctured
  have hu : (D : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by exact_mod_cast hd)
  have hc : (insert t.root t.active).card ≤ t.size + 1 := by
    rw [Finset.card_insert_of_notMem t.root_inactive]
    exact Nat.add_le_add_right t.card_le _
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have hs : energy TG D t.active.powerset ≤ energy TG D (insert t.root t.active).powerset := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr (Finset.subset_insert _ _)) (fun _ _ _ ↦ by positivity)
  refine hs.trans ((short_magnet hw t.root hu).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (escape_cost_le hc _))
    (magnet_nonneg _ _ (by positivity) hu)

open Domain

omit [Fact (2 < L)] in
theorem Domain.relative_weighted [NeZero D] (t : Domain L) (hd : 2 ≤ D) :
    Real.exp (-escapeCost t.size D) * (∫ x, partition t.active x ^ 2 ∂law L D) ≤
      ∫ x, partition t.active x ^ 2 * (1 - t.P D x) ∂law L D := by
  rw [(partition_energy _).2]
  refine (t.relative_magnet hd).trans_eq ?_
  rw [← weighted_identity t.root_inactive]
  apply integral_congr_ae
  filter_upwards [t.cavity (D := D)] with x hx
  rw [hx]

end PEPSProofs.AmplitudeFinitePowers

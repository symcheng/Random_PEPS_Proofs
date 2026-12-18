import PEPSProofs.ReadoutWickSpin
import PEPSProofs.ReadoutContourCountPeeling

/-! Summing the internal four-copy edge weights along a rooted support order. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Multiply one weight per edge internal to `S`, using the vertex order
to choose the orientation of each edge. -/
def supportEdgeProduct (weight : V → V → ℝ) (S : Finset V) : ℝ :=
  ∏ x ∈ S, ∏ y ∈ S,
    if G.Adj x y ∧ x < y then weight x y else 1

noncomputable def wickInteriorWeight {J : Type*} [Fintype J] [DecidableEq J]
    (d : ℝ) (S : Finset V) (σ : V → Equiv.Perm J) : ℝ :=
  supportEdgeProduct G (fun x y ↦ wickSpinEdgeWeight d (σ x) (σ y)) S

theorem supportEdgeProduct_nonneg (weight : V → V → ℝ) (S : Finset V)
    (hnonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ weight x y) : 0 ≤ supportEdgeProduct G weight S := by
  unfold supportEdgeProduct
  refine Finset.prod_nonneg fun x hx ↦ Finset.prod_nonneg fun y hy ↦ ?_
  split_ifs
  · exact hnonneg x hx y hy
  · norm_num

theorem supportEdgeProduct_congr (S : Finset V) {weight weight' : V → V → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, weight x y = weight' x y) :
    supportEdgeProduct G weight S = supportEdgeProduct G weight' S := by
  unfold supportEdgeProduct
  exact Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun y hy ↦ by rw [h x hx y hy]

private theorem wickInteriorWeight_nonneg {d : ℝ} (hd : 0 ≤ d) (S : Finset V) (σ : V → WickSpin) :
    0 ≤ wickInteriorWeight G d S σ := by
  exact supportEdgeProduct_nonneg G _ S fun _ _ _ _ ↦ wickSpinEdgeWeight_nonneg hd _ _

theorem supportEdgeProduct_insert (weight : V → V → ℝ) (S : Finset V) (v : V) (hv : v ∉ S)
    (hsymm : ∀ w ∈ S, weight v w = weight w v) :
    supportEdgeProduct G weight (insert v S) = supportEdgeProduct G weight S *
      ∏ w ∈ S.filter (G.Adj v), weight w v := by
  unfold supportEdgeProduct
  rw [Finset.prod_insert hv, Finset.prod_filter]
  simp_rw [Finset.prod_insert hv]
  simp only [lt_irrefl, and_false, ite_false, one_mul, Finset.prod_mul_distrib]
  have hpair : (∏ w ∈ S, if G.Adj v w ∧ v < w then weight v w else 1) *
      (∏ w ∈ S, if G.Adj w v ∧ w < v then weight w v else 1) =
      ∏ w ∈ S, if G.Adj v w then weight w v else 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w hw
    have hne : v ≠ w := fun h ↦ hv (h ▸ hw)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases h : G.Adj v w
      · simp [h, h.symm, hlt, hlt.not_gt, hsymm w hw]
      · have h' : ¬ G.Adj w v := fun e ↦ h e.symm
        simp [h, h']
    · by_cases h : G.Adj v w
      · simp [h, h.symm, hgt, hgt.not_gt]
      · have h' : ¬ G.Adj w v := fun e ↦ h e.symm
        simp [h, h']
  rw [← hpair]
  ac_rfl

private theorem wickSpinPredecessorSum_le {d : ℝ} (hd : 1 ≤ d) (S : Finset V) (v : V)
    (hpos : 0 < supportDegree G S v) (hle : supportDegree G S v ≤ 2) (σ : V → WickSpin) :
    (∑ t ∈ wickSpinStates, ∏ w ∈ S.filter (G.Adj v), wickSpinEdgeWeight d (σ w) t) ≤
      if supportDegree G S v = 1 then spinCharge d else spinCharge (d ^ 2) := by
  by_cases hone : supportDegree G S v = 1
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hone
    rw [ite_eq_left hone, hw]
    simpa using wickSpinRow_le hd (σ w)
  · have htwo : supportDegree G S v = 2 := by omega
    obtain ⟨w, z, hwz, hw⟩ := Finset.card_eq_two.mp htwo
    rw [ite_eq_right hone, hw]
    simpa [Finset.prod_pair hwz] using wickSpinTwoPredecessors_le hd (σ w) (σ z)

/-- Extend a support spin assignment by the identity off the support. -/
def spinAt {A : Type*} [One A] (S : Finset V) (σ : ∀ v ∈ S, A) (v : V) : A :=
  if h : v ∈ S then σ v h else 1

theorem spinAt_cons_self {A : Type*} [One A] (S : Finset V) (v : V) (t : A) (σ : ∀ x ∈ S, A) :
    spinAt (insert v S) (Finset.Pi.cons S v t σ) v = t := by
  simp [spinAt]

theorem spinAt_cons_of_mem {A : Type*} [One A] {S : Finset V} {v x : V} (hv : v ∉ S) (hx : x ∈ S)
    (t : A) (σ : ∀ x ∈ S, A) :
    spinAt (insert v S) (Finset.Pi.cons S v t σ) x = spinAt S σ x := by
  have hne : v ≠ x := fun e ↦ hv (e ▸ hx)
  rw [spinAt, dite_eq_left (Finset.mem_insert_of_mem hx), Finset.Pi.cons_ne hne, spinAt, dite_eq_left hx]

theorem sum_spin_pi_insert {A : Type*} [DecidableEq A] (S : Finset V) (v : V) (hv : v ∉ S)
    (choices : V → Finset A) (f : (∀ x ∈ insert v S, A) → ℝ) :
    (∑ σ ∈ (insert v S).pi choices, f σ) =
      ∑ σ ∈ S.pi choices, ∑ t ∈ choices v, f (Finset.Pi.cons S v t σ) := by
  classical
  have hdis (a) (_ : a ∈ choices v) (b) (_ : b ∈ choices v) (hab : a ≠ b) :
      Disjoint ((S.pi choices).image (Finset.Pi.cons S v a))
        ((S.pi choices).image (Finset.Pi.cons S v b)) := by
    refine Finset.disjoint_left.mpr fun σ ha hb ↦ ?_
    obtain ⟨σa, _, hσa⟩ := Finset.mem_image.mp ha
    obtain ⟨σb, _, hσb⟩ := Finset.mem_image.mp hb
    have h := congrArg (fun f ↦ f v (Finset.mem_insert_self v S)) (hσa.trans hσb.symm)
    exact hab (by simpa using h)
  rw [Finset.pi_insert hv, Finset.sum_biUnion hdis, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact Finset.sum_image (fun _ _ _ _ e ↦ Finset.Pi.cons_injective hv e)

/-- Sum the site and edge products over the allowed spin assignments on `S`. -/
def supportSpinSum {A : Type*} [One A] [DecidableEq A] (choices : V → Finset A)
    (weight : A → A → ℝ) (site : V → A → ℝ) (S : Finset V) : ℝ :=
  ∑ σ ∈ S.pi choices, (∏ v ∈ S, site v (spinAt S σ v)) *
    supportEdgeProduct G (fun x y ↦ weight (spinAt S σ x) (spinAt S σ y)) S

theorem supportSpinSum_insert {A : Type*} [One A] [DecidableEq A] (choices : V → Finset A)
    (weight : A → A → ℝ) (hsymm : ∀ a b, weight a b = weight b a) (site : V → A → ℝ)
    (S : Finset V) {v : V} (hv : v ∉ S) :
    supportSpinSum G choices weight site (insert v S) =
      ∑ σ ∈ S.pi choices,
        ((∏ x ∈ S, site x (spinAt S σ x)) *
          supportEdgeProduct G (fun x y ↦ weight (spinAt S σ x) (spinAt S σ y)) S) *
          (∑ t ∈ choices v, site v t * ∏ x ∈ S.filter (G.Adj v), weight (spinAt S σ x) t) := by
  unfold supportSpinSum
  rw [sum_spin_pi_insert S v hv]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let τ := spinAt (insert v S) (Finset.Pi.cons S v t σ)
  change (∏ x ∈ insert v S, site x (τ x)) * supportEdgeProduct G (fun x y ↦ weight (τ x) (τ y)) (insert v S) = _
  have ht : τ v = t := spinAt_cons_self S v t σ
  have hOld (x) (hx : x ∈ S) : τ x = spinAt S σ x := spinAt_cons_of_mem hv hx t σ
  rw [Finset.prod_insert hv, supportEdgeProduct_insert G _ S v hv (fun w _ ↦ hsymm _ _), ht,
    supportEdgeProduct_congr G S (fun x hx y hy ↦ by rw [hOld x hx, hOld y hy])]
  have hsites : (∏ x ∈ S, site x (τ x)) = ∏ x ∈ S, site x (spinAt S σ x) :=
    Finset.prod_congr rfl fun x hx ↦ by rw [hOld x hx]
  have hedges : (∏ x ∈ S.filter (G.Adj v), weight (τ x) t) =
      ∏ x ∈ S.filter (G.Adj v), weight (spinAt S σ x) t :=
    Finset.prod_congr rfl fun x hx ↦ by rw [hOld x (Finset.mem_filter.mp hx).1]
  rw [hsites, hedges]
  ac_rfl

/-- The root spin is prescribed, and all other support sites use the allowed states. -/
def rootedWickChoices (r : V) (tr : WickSpin) (v : V) : Finset WickSpin :=
  if v = r then {tr} else wickSpinStates

/-- The finite spin sum with a prescribed root, local physical weights, and all
edges of the induced support. Sites outside `S` do not carry spin choices here. -/
noncomputable def rootedWickSpinSum (d : ℝ) (S : Finset V) (r : V) (tr : WickSpin)
    (W : V → WickSpin → ℝ) : ℝ :=
  supportSpinSum G (rootedWickChoices r tr) (wickSpinEdgeWeight d) W S

private theorem rootedWickSpinSum_insert (d : ℝ) (S : Finset V) {v r : V} (hv : v ∉ S)
    (tr : WickSpin) (W : V → WickSpin → ℝ) :
    rootedWickSpinSum G d (insert v S) r tr W =
      ∑ σ ∈ S.pi (rootedWickChoices r tr),
        ((∏ x ∈ S, W x (spinAt S σ x)) * wickInteriorWeight G d S (spinAt S σ)) *
          (∑ t ∈ rootedWickChoices r tr v, W v t *
            ∏ x ∈ S.filter (G.Adj v), wickSpinEdgeWeight d (spinAt S σ x) t) :=
  supportSpinSum_insert G (rootedWickChoices r tr) (wickSpinEdgeWeight d)
    (fun s t ↦ by simp only [wickSpinEdgeWeight, wickSpinDistance_comm s t]) W S hv

theorem rootedPeeling_root_card {r : V} {S : Finset V} {k : ℕ}
    (h : RootedPeeling G r S k) : r ∈ S ∧ k ≤ S.card - 1 := by
  induction h with
  | root => simp
  | @append S k v _ hv _ _ ih =>
    refine ⟨Finset.mem_insert_of_mem ih.1, ?_⟩
    rw [Finset.card_insert_of_notMem hv]
    have hcard := Finset.card_pos.mpr ⟨r, ih.1⟩
    split <;> omega

/-- The normalized four-copy spin sum pays one `K(d)` per one-predecessor site and
one `K(d²)` per two-predecessor site. A common nonroot physical weight contributes
one independent factor per nonroot site. -/
theorem rootedWickSpinSum_le {r : V} {S : Finset V} {k : ℕ} (h : RootedPeeling G r S k)
    {d : ℝ} (hd : 1 ≤ d) (tr : WickSpin) (W : V → WickSpin → ℝ) {c u : ℝ}
    (hW0 : ∀ v σ, 0 ≤ W v σ) (hroot : W r tr ≤ c) (hu : 0 ≤ u)
    (hW : ∀ v ≠ r, ∀ σ ∈ wickSpinStates, W v σ ≤ u) :
    rootedWickSpinSum G d S r tr W ≤
      c * u ^ (S.card - 1) * spinCharge d ^ k * spinCharge (d ^ 2) ^ (S.card - 1 - k) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hkd : 0 ≤ spinCharge d := by unfold spinCharge; positivity
  have hkd₂ : 0 ≤ spinCharge (d ^ 2) := by unfold spinCharge; positivity
  induction h with
  | root =>
    have hs : ({r} : Finset V) = insert r ∅ := by simp
    rw [hs, rootedWickSpinSum_insert G d ∅ (by simp)]
    simpa [rootedWickChoices, wickInteriorWeight, supportEdgeProduct] using hroot
  | @append S k v hprev hv hpos hle ih =>
    obtain ⟨hr, hk⟩ := rootedPeeling_root_card G hprev
    have hcard0 : 0 < S.card := Finset.card_pos.mpr ⟨r, hr⟩
    have hne : v ≠ r := fun e ↦ hv (e ▸ hr)
    let K := if supportDegree G S v = 1 then spinCharge d else spinCharge (d ^ 2)
    have hK : 0 ≤ K := by unfold K; split <;> assumption
    have hlocal (σ : ∀ x ∈ S, WickSpin) :
        (∑ t ∈ rootedWickChoices r tr v, W v t *
            ∏ x ∈ S.filter (G.Adj v), wickSpinEdgeWeight d (spinAt S σ x) t) ≤ u * K := by
      rw [rootedWickChoices, ite_eq_right hne]
      calc
        _ ≤ ∑ t ∈ wickSpinStates, u *
            ∏ x ∈ S.filter (G.Adj v), wickSpinEdgeWeight d (spinAt S σ x) t :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hW v hne t ht)
            (Finset.prod_nonneg fun x _ ↦ wickSpinEdgeWeight_nonneg hd0 _ _)
        _ = u * ∑ t ∈ wickSpinStates,
              ∏ x ∈ S.filter (G.Adj v), wickSpinEdgeWeight d (spinAt S σ x) t := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (wickSpinPredecessorSum_le G hd S v hpos hle _) hu
    have hstep : rootedWickSpinSum G d (insert v S) r tr W ≤
        rootedWickSpinSum G d S r tr W * (u * K) := by
      rw [rootedWickSpinSum_insert G d S hv tr W, rootedWickSpinSum, supportSpinSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hlocal σ)
        (mul_nonneg (Finset.prod_nonneg fun x _ ↦ hW0 x _) (wickInteriorWeight_nonneg G hd0 S _))
    refine hstep.trans ((mul_le_mul_of_nonneg_right ih (mul_nonneg hu hK)).trans_eq ?_)
    rw [Finset.card_insert_of_notMem hv]
    by_cases hone : supportDegree G S v = 1
    · dsimp only [K]
      simp only [ite_eq_left hone]
      have hcard : S.card + 1 - 1 = S.card - 1 + 1 := by omega
      have hpow : S.card + 1 - 1 - (k + 1) = S.card - 1 - k := by omega
      rw [hpow, hcard, pow_succ u, pow_succ (spinCharge d)]
      ring
    · dsimp only [K]
      simp only [ite_eq_right hone, add_zero]
      have hcard : S.card + 1 - 1 = S.card - 1 + 1 := by omega
      have hpow : S.card + 1 - 1 - k = S.card - 1 - k + 1 := by omega
      rw [hpow, hcard, pow_succ u, pow_succ (spinCharge (d ^ 2))]
      ring

end PEPSProofs.ReadoutBorn

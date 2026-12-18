import PEPSProofs.CheckerboardSevenBondUndirected

/-! Insert vertices of a connected lift. A gauge is held for each support edge
whose second endpoint has yet to be inserted. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (h : V → Option (Fin 2)) (r : V) (c : V → Bool)

def liftSite (x : V) (y : WickEightSpin) : ℝ :=
  sitePrice h r x y * kernel 7 y 1 ^ (4 - supportDegree G S x)

def frontierSite (T : Finset V) (x : V) (y : WickEightSpin) : ℝ :=
  liftSite G S h r x y * (gauge sevenGauge (c x) y : ℝ) ^
    (supportDegree G S x - supportDegree G T x)

theorem frontierSite_nonneg (T : Finset V) (x : V)
    {y : WickEightSpin} (hy : y ∈ wickEightSpinStates) : 0 ≤ frontierSite G S h r c T x y := by
  have hk := kernel_nonneg (D := 7) y 1
  have hg := sevenGauge_spin_pos (c x) hy
  unfold frontierSite liftSite sitePrice
  split <;> positivity

omit [LinearOrder V] in
theorem degree_mono {T : Finset V} (hT : T ⊆ S) (x : V) :
    supportDegree G T x ≤ supportDegree G S x := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ hT)

theorem pay_neighbour {T : Finset V} {v : V} (hv : v ∉ T) (hs : insert v T ⊆ S)
    (hc : ∀ a b, G.Adj a b → c b = !(c a)) (x : V) (y : WickEightSpin) :
    frontierSite G S h r c (insert v T) x y *
      (if G.Adj v x then (gauge sevenGauge (!(c v)) y : ℝ) else 1) =
      frontierSite G S h r c T x y := by
  by_cases he : G.Adj v x
  · have ha : supportDegree G (insert v T) x = supportDegree G T x + 1 := by
      have hn : v ∉ T.filter (G.Adj x) := fun m ↦ hv (Finset.mem_filter.mp m).1
      rw [supportDegree, Finset.filter_insert, ite_eq_left he.symm, Finset.card_insert_of_notMem hn]
      rfl
    have hd := degree_mono G S hs x
    rw [ite_eq_left he, ← hc v x he, frontierSite, frontierSite, mul_assoc, ← pow_succ]
    rw [show supportDegree G S x - supportDegree G (insert v T) x + 1 =
        supportDegree G S x - supportDegree G T x by omega]
  have hn : ¬G.Adj x v := fun e ↦ he e.symm
  simp [frontierSite, supportDegree, Finset.filter_insert, hn, he]

theorem pay_neighbours {T : Finset V} {v : V} (hv : v ∉ T) (hs : insert v T ⊆ S)
    (hc : ∀ a b, G.Adj a b → c b = !(c a)) (σ : V → WickEightSpin) :
    (∏ x ∈ T, frontierSite G S h r c (insert v T) x (σ x)) *
      (∏ x ∈ T.filter (G.Adj v), (gauge sevenGauge (!(c v)) (σ x) : ℝ)) =
      ∏ x ∈ T, frontierSite G S h r c T x (σ x) := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ pay_neighbour G S h r c hv hs hc x (σ x)

def liftRate (b : Bool) (d : ℕ) : ℝ :=
  ((7 : ℝ)⁻¹) ^ (2 * (4 - d)) * Real.exp (4 * (((spinDual b d : ℝ) + 10) / 10000000))

def oneRate : ℝ := Real.exp (4 * (437358 / 10000000 : ℝ))

theorem liftRate_split (b : Bool) (d i : ℕ) :
    ((7 : ℝ)⁻¹) ^ (2 * (4 - d)) * Real.exp (4 * (spinCharge b d i : ℝ)) =
      liftRate b d * oneRate ^ (if i = 1 then 1 else 0) := by
  unfold liftRate oneRate spinCharge
  split <;> push_cast
  · rw [pow_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [pow_zero, mul_one, add_zero]

theorem frontier_row (H : SpinChecks) (hw : ∀ x, c x = true → h x = none)
    {T : Finset V} {v : V} (hr : v ≠ r) (hs : insert v T ⊆ S)
    (hd : supportDegree G S v ≤ 4) (h₁ : 0 < supportDegree G T v)
    (h₂ : supportDegree G T v ≤ 2)
    (σ : V → WickEightSpin) (hσ : ∀ x ∈ T, σ x ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates, frontierSite G S h r c (insert v T) v y *
      ∏ x ∈ T.filter (G.Adj v), kernel 7 (σ x) y) ≤
      (liftRate (c v) (supportDegree G S v) *
        oneRate ^ (if supportDegree G T v = 1 then 1 else 0)) *
      ∏ x ∈ T.filter (G.Adj v), (gauge sevenGauge (!(c v)) (σ x) : ℝ) := by
  have ht := degree_mono G S (Finset.Subset.trans (Finset.subset_insert v T) hs) v
  have hp : (c v, supportDegree G S v, supportDegree G T v) ∈ spinColumns :=
    (mem_spinColumns _ _ _).mpr ⟨h₁.trans_le ht, hd, h₁, le_min ht h₂⟩
  have he : supportDegree G (insert v T) v = supportDegree G T v := by
    simp [supportDegree, Finset.filter_insert]
  have hsite (y : WickEightSpin) : frontierSite G S h r c (insert v T) v y =
      liftSite G S h r v y * (gauge sevenGauge (c v) y : ℝ) ^
        (supportDegree G S v - supportDegree G T v) := by rw [frontierSite, he]
  simp only [hsite, liftSite]
  rw [← liftRate_split, mul_assoc]
  exact siteRow_of_spinChecks H h hr (hw v) (T.filter (G.Adj v)) σ hp
    (fun x hx ↦ hσ x (Finset.mem_filter.mp hx).1)

def liftSum (T : Finset V) :=
  supportSpinSum G (fun _ ↦ wickEightSpinStates) (kernel 7) (frontierSite G S h r c T) T

theorem liftSum_insert (H : SpinChecks) (hw : ∀ x, c x = true → h x = none)
    (hc : ∀ a b, G.Adj a b → c b = !(c a))
    {T : Finset V} {v : V} (hr : v ≠ r) (hv : v ∉ T) (hs : insert v T ⊆ S)
    (hd : supportDegree G S v ≤ 4) (h₁ : 0 < supportDegree G T v)
    (h₂ : supportDegree G T v ≤ 2) :
    liftSum G S h r c (insert v T) ≤ liftSum G S h r c T *
      (liftRate (c v) (supportDegree G S v) *
        oneRate ^ (if supportDegree G T v = 1 then 1 else 0)) := by
  rw [liftSum, supportSpinSum_insert G _ _ kernel_comm _ T hv, liftSum, supportSpinSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  have hm (x : V) (hx : x ∈ T) : spinAt T σ x ∈ wickEightSpinStates := by
    rw [spinAt, dite_eq_left hx]
    exact Finset.mem_pi.mp hσ x hx
  refine (mul_le_mul_of_nonneg_left (frontier_row G S h r c H hw hr hs hd h₁ h₂ (spinAt T σ) hm)
    (mul_nonneg (Finset.prod_nonneg fun x hx ↦ frontierSite_nonneg G S h r c _ x (hm x hx))
      (supportEdgeProduct_nonneg G _ T fun _ _ _ _ ↦ kernel_nonneg _ _))).trans_eq ?_
  rw [← pay_neighbours G S h r c hv hs hc (spinAt T σ)]
  rw [mul_comm (liftRate _ _ * _), mul_mul_mul_comm, ← mul_assoc]

theorem liftSum_root : liftSum G S h r c {r} ≤ 37577 := by
  have he (y : WickEightSpin) (hy : y ∈ wickEightSpinStates) :
      frontierSite G S h r c {r} r y ≤ 1 := by
    have hk : kernel 7 y 1 ≤ 1 := by
      rw [kernel_boundary _ _ (Or.inr rfl)]
      exact pow_le_one₀ (by positivity) (by norm_num)
    rw [frontierSite, liftSite, sitePrice, ite_eq_right (by simp), one_mul]
    exact (mul_le_mul (pow_le_one₀ (kernel_nonneg _ _) hk)
      (pow_le_one₀ (sevenGauge_spin_pos _ hy).le (sevenGauge_le_one _ hy))
      (pow_nonneg (sevenGauge_spin_pos _ hy).le _) zero_le_one).trans_eq (one_mul _)
  have hb := Finset.sum_le_sum he
  rw [liftSum, show ({r} : Finset V) = insert r ∅ by simp,
    supportSpinSum_insert G _ _ kernel_comm _ ∅ (by simp)]
  simpa [supportEdgeProduct, wickEightSpinStates_card] using hb

theorem liftSum_le (H : SpinChecks) (hw : ∀ x, c x = true → h x = none)
    (hc : ∀ a b, G.Adj a b → c b = !(c a)) (hd : ∀ x ∈ S, supportDegree G S x ≤ 4)
    {T : Finset V} {k : ℕ} (hp : RootedPeeling G r T k) (hs : T ⊆ S) :
    r ∈ T ∧ liftSum G S h r c T ≤
      37577 * (∏ x ∈ T.erase r, liftRate (c x) (supportDegree G S x)) * oneRate ^ k := by
  induction hp with
  | root => exact ⟨by simp, by simpa using liftSum_root G S h r c⟩
  | @append T k v _ hv h₁ h₂ ih =>
    obtain ⟨hr, hu⟩ := ih (Finset.Subset.trans (Finset.subset_insert v T) hs)
    have hn : v ≠ r := fun e ↦ hv (e.symm ▸ hr)
    refine ⟨Finset.mem_insert_of_mem hr, ?_⟩
    refine (liftSum_insert G S h r c H hw hc hn hv hs (hd v (hs (Finset.mem_insert_self _ _)))
      h₁ h₂).trans ?_
    refine (mul_le_mul_of_nonneg_right hu (by unfold liftRate oneRate; positivity)).trans_eq ?_
    rw [Finset.erase_insert_of_ne hn, Finset.prod_insert (fun h ↦ hv (Finset.mem_erase.mp h).2),
      pow_add]
    ac_rfl

/-- On the final support all temporary gauge powers disappear. The root
has no row assumption and its spin sum costs at most 37,577. -/
theorem lift_spin_bound (H : SpinChecks) (hw : ∀ x, c x = true → h x = none)
    (hc : ∀ a b, G.Adj a b → c b = !(c a)) (hd : ∀ x ∈ S, supportDegree G S x ≤ 4)
    {k : ℕ} (hp : RootedPeeling G r S k) :
    supportSpinSum G (fun _ ↦ wickEightSpinStates) (kernel 7) (liftSite G S h r) S ≤
      37577 * (∏ x ∈ S.erase r, liftRate (c x) (supportDegree G S x)) * oneRate ^ k := by
  have he : frontierSite G S h r c S = liftSite G S h r := by
    funext x y
    rw [frontierSite, Nat.sub_self, pow_zero, mul_one]
  have hb := (liftSum_le G S h r c H hw hc hd hp (Finset.Subset.refl S)).2
  rwa [liftSum, he] at hb

end PEPSProofs.ReadoutBorn.CheckerboardSeven

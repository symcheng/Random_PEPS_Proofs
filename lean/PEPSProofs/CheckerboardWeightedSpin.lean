import PEPSProofs.CheckerboardWeightedRows
import PEPSProofs.ReadoutWickEightGaugeBoundary
import PEPSProofs.ReadoutWickFieldPeeling
import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.BornTiltSupportSecondMoment
import TNLean.PEPS.TorusNativeOrientation

/-! Spend part of the physical weight on internal edges with two
non-transposition spins. Independence of the target set guarantees
an unmeasured endpoint on every such edge. -/

open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open ManyBody (Edge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardWeighted

variable {V : Type*} [Fintype V] [LinearOrder V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {p : ℕ}

variable (c : CheckerboardWeighted) {D q : ℕ}

private def site (K : Finset V) (σ : V → WickSpin) (x : V) : ℝ :=
  if x ∈ K ∨ wickSpinLength (σ x) = 1 then 1 else (c.long : ℝ) / 63

omit [Fintype V] in
private theorem site_bounds (K : Finset V) (σ : V → WickSpin) (x : V) :
    0 ≤ c.site K σ x ∧ c.site K σ x ≤ 1 := by
  unfold site
  split <;> cases c <;> norm_num [long]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem site_pair {K : Finset V} (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (σ : V → WickSpin) {x y : V} (he : G.Adj x y) :
    c.site K σ x * c.site K σ y ≤ c.discount (σ x) (σ y) := by
  by_cases ht : wickSpinLength (σ x) = 1 ∨ wickSpinLength (σ y) = 1
  · rw [c.discount_eq_one ht]
    exact (mul_le_of_le_one_right (c.site_bounds _ _ _).1 (c.site_bounds _ _ _).2).trans
      (c.site_bounds _ _ _).2
  refine le_trans ?_ (c.discount_bounds _ _).1
  obtain ⟨hx, hy⟩ := not_or.mp ht
  by_cases hm : x ∈ K
  · have hn : y ∉ K := fun hn ↦ hK x hm y hn he
    simp [site, hm, hn, hy]
  rw [show c.site K σ x = (c.long : ℝ) / 63 by simp [site, hm, hx]]
  exact mul_le_of_le_one_right (by positivity) (c.site_bounds _ _ _).2

private theorem discount_product (hHG : H ≤ G) (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S K : Finset V) (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y) (σ : V → WickSpin) :
    (∏ x ∈ S, c.site K σ x ^ 4) ≤ supportEdgeProduct H (fun x y ↦ c.discount (σ x) (σ y)) S := by
  rw [← prod_edge_sites_of_degree_four hdeg, ← prod_wickInteriorEdges hHG, wickInteriorEdges,
    Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro e _
    exact mul_nonneg (ite_nonneg (c.site_bounds _ _ _).1 zero_le_one)
      (ite_nonneg (c.site_bounds _ _ _).1 zero_le_one)
  intro e _
  by_cases h : e.val.1 ∈ S ∧ e.val.2 ∈ S ∧ H.Adj e.val.1 e.val.2
  · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2.1]
    exact c.site_pair hK σ (hHG h.2.2)
  rw [ite_eq_right h]
  have upper (v : V) : (if v ∈ S then c.site K σ v else 1) ≤ 1 := by
    split <;> first | exact (c.site_bounds _ _ _).2 | exact le_rfl
  exact (mul_le_of_le_one_right (ite_nonneg (c.site_bounds _ _ _).1 zero_le_one) (upper _)).trans
    (upper _)

theorem row_budget (hq : c.minRows ≤ q) :
    0 < q ∧ 1 / (q : ℝ) ≤ ((c.long : ℝ) / 63) ^ 4 ∧ 1 / (q : ℝ) ≤ 1 := by
  have hm : 0 < c.minRows := by cases c <;> decide
  have he : 1 / (q : ℝ) ≤ 1 / (c.minRows : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq)
  refine ⟨lt_of_lt_of_le hm hq, he.trans ?_, he.trans ?_⟩ <;>
    cases c <;> norm_num [minRows, long]

omit [Fintype V] in
theorem physical_site (hq : c.minRows ≤ q) (hp : q ≤ p) (K : Finset V) (a : K → Fin p)
    (σ : V → WickSpin) (v : V) (hv : σ v ∈ wickSpinStates) :
    ((bornSupportRowCount (bornSupportOutcome K a v) : ℝ)⁻¹) ^ wickSpinLength (σ v) ≤
      (if v ∈ K then 1 else 1 / (q : ℝ)) * c.site K σ v ^ 4 := by
  by_cases hk : v ∈ K
  · simp [bornSupportOutcome, bornSupportRowCount, hk, site]
  obtain ⟨hq₀, hlong, hq₁⟩ := c.row_budget hq
  have h : (p : ℝ)⁻¹ ≤ 1 / (q : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hp)
  simp only [bornSupportOutcome, bornSupportRowCount, dite_eq_right hk, ite_eq_right hk,
    site, or_iff_right hk, Option.elim_none]
  split
  next h₁ => simpa [h₁] using h
  next h₁ =>
    have hl := wickSpinLength_pos_of_mem _ hv
    refine le_trans (pow_le_pow_left₀ (by positivity) h _) ?_
    refine le_trans (pow_le_pow_of_le_one (by positivity) hq₁
      (show 2 ≤ wickSpinLength (σ v) by omega)) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hlong (by positivity)

/-- Pay one factor 1/q per unmeasured site first. Its remaining
physical weight pays for discounts on all four incident bonds. -/
theorem physical_discount (hq : c.minRows ≤ q) (hp : q ≤ p) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S K : Finset V) (a : K → Fin p) (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) ≤
      (1 / (q : ℝ)) ^ (S \ K).card * supportEdgeProduct H (fun x y ↦ c.discount (σ x) (σ y)) S := by
  obtain ⟨_, hin, hout⟩ := Finset.mem_filter.mp hσ
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun x _ hx ↦ by simp [hout x hx, wickSpinLength])]
  refine le_trans (Finset.prod_le_prod₀ (s := S) (fun x _ ↦ by positivity)
    (fun x hx ↦ c.physical_site hq hp K a σ x (hin x hx))) ?_
  rw [Finset.prod_mul_distrib]
  have hs : (∏ x ∈ S, if x ∈ K then (1 : ℝ) else 1 / (q : ℝ)) = (1 / (q : ℝ)) ^ (S \ K).card := by
    have hf : S.filter (fun x ↦ x ∉ K) = S \ K := by ext; simp
    rw [Finset.prod_ite]
    simp [hf]
  rw [hs]
  exact mul_le_mul_of_nonneg_left (c.discount_product hHG hdeg S K hK σ) (by positivity)

private theorem edge_product (S : Finset V) (σ : V → WickSpin) :
    supportEdgeProduct H (fun x y ↦ c.edge D (σ x) (σ y)) S =
      supportEdgeProduct H (fun x y ↦ wickSpinEdgeWeight D (σ x) (σ y) /
        (c.gauge (σ x) * c.gauge (σ y))) S * supportEdgeProduct H (fun x y ↦ c.discount (σ x) (σ y)) S := by
  simp only [← prod_wickInteriorEdges (le_refl H), edge, Finset.prod_mul_distrib]

theorem field_le (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S K : Finset V) (a : K → Fin p) (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G D σ ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ supportBoundaryCount G S) *
        (16 ^ (wickLostInteriorEdges G H S).card *
          ((∏ x ∈ S, c.gauge (σ x) ^ 4) * supportEdgeProduct H (fun x y ↦ c.edge D (σ x) (σ y)) S)) := by
  obtain ⟨_, hin, hout⟩ := Finset.mem_filter.mp hσ
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast le_trans (by cases c <;> decide : 1 ≤ c.dim) hd
  have he := wickGraphSpinWeight_le_gauged_of_boundary hHG hdeg hD
    (by norm_num : (1 : ℝ) ≤ 4) S c.gauge c.gauge_pos σ
    (fun x hx ↦ c.crossing hd (hin x hx))
    (fun x _ ↦ by simpa only [one_div] using (c.gauge_bounds (σ x)).1) hout
  rw [show (4 : ℝ) ^ 2 = 16 by norm_num] at he
  have hn : 0 ≤ supportEdgeProduct H (fun x y ↦ c.discount (σ x) (σ y)) S :=
    supportEdgeProduct_nonneg H _ S fun x _ y _ ↦ (by positivity : (0 : ℝ) ≤ c.long / 63).trans
      (c.discount_bounds _ _).1
  refine (mul_le_mul (c.physical_discount hq hp hHG hdeg S K a hK σ hσ) he
    (wickGraphSpinWeight_nonneg (by positivity) σ) (mul_nonneg (by positivity) hn)).trans_eq ?_
  rw [edge_product]
  ac_rfl

/-- Freeze the spin at the first hole, and keep the second hole
only until enlarging the nonnegative sum. -/
theorem orientation (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (K : Finset V) (a : K → Fin p) (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (S : Finset V) (v w : V) (r t : Fin 2) (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S)
    {k : ℕ} (order : RootedPeeling H v S k) :
    bornTwoHoleOrientationMoment G D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ supportBoundaryCount G S) *
        (16 ^ (wickLostInteriorEdges G H S).card * (c.bulk ^ S.card * c.ratio ^ k)) := by
  let W (σ : V → WickSpin) := (∏ x ∈ S, c.gauge (σ x) ^ 4) *
    supportEdgeProduct H (fun x y ↦ c.edge D (σ x) (σ y)) S
  let F := (wickSupportFields S).filter (fun σ ↦ σ v = bornTwoHoleFrozenSpin r t)
  have sub : bornTwoHoleFields S v w r t ⊆ F := by
    intro σ hσ
    obtain ⟨hf, he, _⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hf, he⟩
  have hsum : (∑ σ ∈ bornTwoHoleFields S v w r t, W σ) ≤ c.bulk ^ S.card * c.ratio ^ k := by
    calc
      _ ≤ ∑ σ ∈ F, W σ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg sub fun σ _ _ ↦ ?_
        exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (c.gauge_pos _).le 4)
          (supportEdgeProduct_nonneg H _ S fun _ _ _ _ ↦ c.edge_nonneg D _ _)
      _ ≤ _ := by
        unfold F
        rw [sum_wickSupportFields_fixed_root W S hv (bornTwoHoleFrozenSpin_mem r t)]
        exact c.total_le hd order (bornTwoHoleFrozenSpin_mem r t)
  refine (bornTwoHoleOrientationMoment_le_fields K a S v w r t hvw hv hw).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by positivity)))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ hσ ↦ c.field_le hd hq hp hHG hdeg S K a hK σ (Finset.mem_filter.mp hσ).1

/-- Sum over all 21 possible root permutations. This also applies to the
single marked root of the direct Born determinant. -/
theorem field_sum (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (K : Finset V) (a : K → Fin p) (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (S : Finset V) (v : V) (hv : v ∈ S) {k : ℕ} (order : RootedPeeling H v S k) :
    (∑ σ ∈ wickSupportFields S,
      (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G D σ) ≤
      21 * (((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ supportBoundaryCount G S) *
        (16 ^ (wickLostInteriorEdges G H S).card * (c.bulk ^ S.card * c.ratio ^ k))) := by
  let W (σ : V → WickSpin) := (∏ x ∈ S, c.gauge (σ x) ^ 4) *
    supportEdgeProduct H (fun x y ↦ c.edge D (σ x) (σ y)) S
  have hm : ∀ σ ∈ wickSupportFields S, σ v ∈ wickSpinStates :=
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.1 v hv
  have hsum : (∑ σ ∈ wickSupportFields S, W σ) ≤ 21 * (c.bulk ^ S.card * c.ratio ^ k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → WickSpin ↦ σ v) hm]
    refine le_trans (b := ∑ _ ∈ wickSpinStates, c.bulk ^ S.card * c.ratio ^ k)
      (Finset.sum_le_sum fun t ht ↦ ?_) ?_
    · rw [sum_wickSupportFields_fixed_root W S hv ht]
      exact c.total_le hd order ht
    simp [wickSpinStates_card, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum fun σ hσ ↦ c.field_le hd hq hp hHG hdeg S K a hK σ hσ) ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
    (by positivity)) ?_
  exact le_of_eq (by ring)

def seam : ℝ := 16 * c.ratio

/-- The one-predecessor count differs from half the true perimeter
by at most the number of missing interior edges. -/
private theorem seam_le {b k n L m : ℕ} (hL : 0 < L) (hcount : 2 * m + b = 2 * k + 4)
    (hk : (2 * k + 4) * L ≤ b * L + 4 * n) :
    16 ^ m * (c.bulk ^ n * c.ratio ^ k) ≤
      c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (n : ℝ) / L) * c.bulk ^ n := by
  have hml : m * L ≤ 2 * n := by
    rw [← hcount, Nat.add_mul, Nat.mul_assoc] at hk
    omega
  have hm : (m : ℝ) ≤ 2 * (n : ℝ) / L :=
    (le_div_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)).mpr (by exact_mod_cast hml)
  have hk' : (k : ℝ) ≤ b / 2 + (m : ℝ) := by
    have hh : 2 * (m : ℝ) + b = 2 * (k : ℝ) + 4 := by exact_mod_cast hcount
    linarith
  have hr := c.prices.2
  have hb := zero_le_one.trans c.prices.1
  have hr₀ := zero_lt_one.trans_le hr
  have hs : 1 ≤ c.seam := one_le_mul_of_one_le_of_one_le (by norm_num) hr
  calc
    _ ≤ 16 ^ m * (c.bulk ^ n * c.ratio ^ ((b : ℝ) / 2 + m)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr hk'
    _ = c.ratio ^ ((b : ℝ) / 2) * c.seam ^ m * c.bulk ^ n := by
      rw [Real.rpow_add hr₀, Real.rpow_natCast, seam, mul_pow]
      ac_rfl
    _ ≤ _ := by
      rw [← Real.rpow_natCast c.seam m]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hs hm) (by positivity)) (by positivity)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]

local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem torus_orientation (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (K : Finset TV) (a : K → Fin p)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ¬(Γ).Adj x y)
    (S : Finset TV) (v w : TV) (r t : Fin 2) (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    let b := supportBoundaryCount Γ S
    bornTwoHoleOrientationMoment Γ D K a S v w r t ≤
      ((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (S.card : ℝ) / L) * c.bulk ^ S.card) := by
  intro b
  obtain ⟨J, dec, k, hJ, order, hk⟩ := torus_rootedDeletionPeeling S ⟨v, hv⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have he : TNLean.PEPS.instDecidableEqTorusVertex L L = (fun a b : TV ↦ LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  have ho : @RootedPeeling TV LinearOrder.toDecidableEq J dec v S k :=
    (congrArg (fun d ↦ @RootedPeeling TV d J dec v S k) he) ▸ order
  have hc := twice_wickLostInteriorEdges_add_boundary hJ hdeg ho
  have hb := congrArg (fun d : DecidableEq TV ↦ @supportBoundaryCount TV _ d Γ _ S) he
  rw [hb] at hk
  refine (c.orientation hd hq hp hJ hdeg K a hK S v w r t hvw hv hw ho).trans ?_
  have hf := congrArg (fun d : DecidableEq TV ↦
    @SDiff.sdiff (Finset TV) (@Finset.instSDiff _ d) S K) he
  dsimp only [b]
  rw [hb, hf]
  refine mul_le_mul_of_nonneg_left (c.seam_le (NeZero.pos L) hc hk) ?_
  positivity

open MeasureTheory in
/-- Same-draw two-hole activity bound for an arbitrary independent
target set, with both holes allowed to be measured. -/
theorem activity (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (K : Finset TV) (a : K → Fin p)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ¬(Γ).Adj x y)
    (U S : Finset TV) (v w : TV) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports Γ U v w) :
    let b := supportBoundaryCount Γ S
    (∫⁻ z, ENNReal.ofReal
      (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w ^ 2)
        ∂gaussianGraphLaw Γ D p) ≤
      ENNReal.ofReal (8 * (((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (S.card : ℝ) / L) * c.bulk ^ S.card))) := by
  intro b
  obtain ⟨hvS, hwS, _, hSU⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hConn := bornSupportConnected_of_crossRatioSupports hS
  have h₀ := c.torus_orientation hd hq hp K a hK S v w 0 0 hvw hvS hwS hConn
  have h₁ := c.torus_orientation hd hq hp K a hK S v w 1 1 hvw hvS hwS hConn
  have hq₀ := (c.row_budget hq).1
  have hD := lt_of_lt_of_le (by cases c <;> decide : 0 < c.dim) hd
  exact (crossRatioTwoHoleActivity_sq_lintegral_le_spin (by omega : p ≠ 0) hD
    K a U S v w hvw hv hwS hSU).trans (ENNReal.ofReal_le_ofReal (by linarith only [h₀, h₁]))

theorem torus_fields (hd : c.dim ≤ D) (hq : c.minRows ≤ q) (hp : q ≤ p) (K : Finset TV) (a : K → Fin p)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ¬(Γ).Adj x y)
    (S : Finset TV) (v : TV) (hv : v ∈ S)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    let b := supportBoundaryCount Γ S
    (∑ σ ∈ wickSupportFields S,
      (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight Γ D σ) ≤
      21 * (((1 / (q : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (S.card : ℝ) / L) * c.bulk ^ S.card)) := by
  intro b
  obtain ⟨J, dec, k, hJ, order, hk⟩ := torus_rootedDeletionPeeling S ⟨v, hv⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have he : TNLean.PEPS.instDecidableEqTorusVertex L L = (fun a b : TV ↦ LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  have ho : @RootedPeeling TV LinearOrder.toDecidableEq J dec v S k :=
    (congrArg (fun d ↦ @RootedPeeling TV d J dec v S k) he) ▸ order
  have hc := twice_wickLostInteriorEdges_add_boundary hJ hdeg ho
  have hb := congrArg (fun d : DecidableEq TV ↦ @supportBoundaryCount TV _ d Γ _ S) he
  rw [hb] at hk
  refine (c.field_sum hd hq hp hJ hdeg K a hK S v hv ho).trans ?_
  have hf := congrArg (fun d : DecidableEq TV ↦
    @SDiff.sdiff (Finset TV) (@Finset.instSDiff _ d) S K) he
  dsimp only [b]
  rw [hb, hf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 21)
  refine mul_le_mul_of_nonneg_left (c.seam_le (NeZero.pos L) hc hk) ?_
  positivity

end PEPSProofs.ReadoutBorn.CheckerboardWeighted

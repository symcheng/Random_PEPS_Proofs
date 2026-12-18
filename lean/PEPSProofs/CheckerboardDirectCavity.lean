import PEPSProofs.CheckerboardDirectWeight
import PEPSProofs.CheckerboardNeighborhoodPlan

/-! Direct Born comparison for an independent history and an arbitrary mask.
Uniform fourth-moment prices for D ≥ 10 use only one or two closed legs. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)

def single : ℝ := 1278870 / 1000000
def extra : ℝ := 1162580 / 1000000
def base : ℝ := 1025510 / 1000000
def premium : ℝ := 1012872 / 1000000

theorem costs : 1 ≤ single ∧ 1 ≤ extra ∧ 1 ≤ base ∧ 1 ≤ premium := by
  norm_num [single, extra, base, premium]

/-- Both the second-moment absorption and the fourth-power price
are checked at the smallest possible shapes. -/
def Fits (m n : ℕ) (R : ℝ) : Prop :=
  4 < m ∧ 4 < n ∧ 0 ≤ R ∧ (1 / (m : ℝ) + 1) ^ 2 ≤ inverseFourth m ∧
    inverseFourth m * inverseFourth n ≤ R ^ 4

theorem prices :
    Fits 10 20 (single * extra * base * premium) ∧ Fits 20 20 (single * base) ∧
    Fits 100 200 (base * premium) ∧ Fits 200 200 base := by
  norm_num [Fits, single, extra, base, premium, inverseFourth]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D p : ℕ}

def charge (K X : Finset V) (B : ℝ≥0∞) (l : ℝ)
    (v : V) (_ : Finset V) (S : Finset (IncidentEdge G v)) : ℝ≥0∞ :=
  if S.card = 0 then if v ∈ X then ⊤ else B
  else if S.card = 1 then ENNReal.ofReal ((if v ∈ K then single * extra else single) * base) ^ l
  else ENNReal.ofReal base ^ l

theorem one_le_price {x l : ℝ} (hx : 1 ≤ x) (hl : 0 ≤ l) : 1 ≤ ENNReal.ofReal x ^ l := by
  rw [← ENNReal.one_rpow l]
  exact ENNReal.rpow_le_rpow (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx) hl

omit [Fintype V] [DecidableRel G.Adj] in
theorem charges {K X : Finset V} (hK : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y)
    (B : ℝ≥0∞) {l : ℝ} (hl : 0 ≤ l) :
    CheckerboardPlan.Charges (charge (G := G) K X B l) K
      (ENNReal.ofReal single ^ l) (ENNReal.ofReal extra ^ l) (ENNReal.ofReal base ^ l) := by
  obtain ⟨ha, hf, hc, _⟩ := costs
  refine ⟨hK, one_le_price ha hl, one_le_price hf hl, one_le_price hc hl, ?_, ?_⟩
  · intro v U S _ _ hcard
    simp only [charge, hcard, one_ne_zero, ite_false, ite_true]
    split <;> simp only [ENNReal.ofReal_mul (zero_le_one.trans ha),
      ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hf)),
      ENNReal.mul_rpow_of_nonneg _ _ hl, le_refl]
  · intro v U S _ _ hcard
    simp [charge, show S.card ≠ 0 by omega, show S.card ≠ 1 by omega]

omit [Fintype V] [DecidableRel G.Adj] in
theorem row_prices (hD : 10 ≤ D) (hp : 1 < p) {H K : Finset V} (y : H → Fin p)
    (hHK : H ⊆ K) (X U : Finset V) (v : V) (S : Finset (IncidentEdge G v))
    (hS : S.card ≠ 0) (B : ℝ≥0∞) {l : ℝ} (hl : 0 ≤ l) :
    ∃ m n R, Fits m n R ∧ m ≤ bornClosedSiteShape (D ^ S.card) (bornSiteProfile H y v) ∧
      n ≤ p * D ^ S.card ∧ ENNReal.ofReal R ^ l =
        CheckerboardPlan.adjusted (charge K X B l) K (ENNReal.ofReal premium ^ l) v U S := by
  have hd : D ≤ D ^ S.card := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < D by omega) (show 1 ≤ S.card by omega)
  have h₁ : D ^ S.card ≤ bornClosedSiteShape (D ^ S.card) (bornSiteProfile H y v) := by
    unfold bornSiteProfile
    split
    · exact le_rfl
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h₂ := Nat.mul_le_mul (show 2 ≤ p by omega) (hD.trans hd)
  have ha := zero_le_one.trans costs.1
  have hf := zero_le_one.trans costs.2.1
  have hc := zero_le_one.trans costs.2.2.1
  simp only [CheckerboardPlan.adjusted, charge, ite_eq_right hS]
  by_cases hi : S.card = 1
  · by_cases hk : v ∈ K
    · refine ⟨10, 20, _, prices.1, (hD.trans hd).trans h₁, h₂, ?_⟩
      rw [ite_eq_left hi, ite_eq_left hk, ite_eq_left hk, ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg ha hf) hc), ENNReal.mul_rpow_of_nonneg _ _ hl]
    refine ⟨20, 20, _, prices.2.1, ?_, h₂, ?_⟩
    · simpa [bornClosedSiteShape, bornSiteProfile, mt (@hHK v) hk] using h₂
    simp [hi, hk]
  have h₃ : 100 ≤ D ^ S.card := (show 10 ^ 2 ≤ D ^ 2 from Nat.pow_le_pow_left hD 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have h₄ := Nat.mul_le_mul (show 2 ≤ p by omega) h₃
  by_cases hk : v ∈ K
  · refine ⟨100, 200, _, prices.2.2.1, h₃.trans h₁, h₄, ?_⟩
    rw [ite_eq_right hi, ite_eq_left hk, ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hl]
  refine ⟨200, 200, _, prices.2.2.2, ?_, h₄, ?_⟩
  · simpa [bornClosedSiteShape, bornSiteProfile, mt (@hHK v) hk] using h₄
  simp [hi, hk]

variable [NeZero p]

theorem step (hD : 10 ≤ D) (hp : 1 < p) {H K : Finset V} (y : H → Fin p)
    (hHK : H ⊆ K) (X U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, weight H y X (insert v U) U s l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
        CheckerboardPlan.adjusted (charge K X (rootCost p s) l) K
          (ENNReal.ofReal premium ^ l) v U S := by
  intro l
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁.le).1.le
  by_cases h : S.card = 0
  · have hr : 1 ≤ if v ∈ K then ENNReal.ofReal premium ^ l else 1 := by
      split
      · exact one_le_price costs.2.2.2 hl
      exact le_rfl
    apply Filter.Eventually.mono _ (fun r a ↦ le_trans a (le_mul_of_one_le_right' hr))
    by_cases hx : v ∈ X
    · exact Filter.Eventually.of_forall fun _ ↦ by simp [charge, h, hx]
    simpa only [charge, h, ite_true, ite_eq_right hx] using
      root (G := G) (by omega : D ≠ 0) hp H y X U v hv hx hs hs₁
  obtain ⟨m, n, R, ⟨hm, hn, hR, hP, hprice⟩, ht, hz, he⟩ :=
    row_prices hD hp y hHK X U v S h (rootCost p s) hl
  simp only [← he]
  exact nonroot (by omega : D ≠ 0) hp H y X U v hv S hS hs hs₁.le hR hm hn ht hz hP hprice

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Both inverses and the remaining positive prefix power under the exterior
Born weight. The independent set may include the insertion as well as H. -/
theorem cavity (hD : 10 ≤ D) (hp : 1 < p) (S X H K : Finset TV) (y : H → Fin p)
    (hHK : H ⊆ K) (r : TV) (hr : r ∈ S) (hrX : r ∉ X)
    (hS : ((Γ).induce (S : Set TV)).Connected)
    (hK : ∀ x ∈ K, ∀ v ∈ K, ¬(Γ).Adj x v)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    letI : DecidableEq TV := LinearOrder.toDecidableEq
    let W := closedSupportNeighborhood Γ S
    let b := supportBoundaryCount Γ S
    let l := 2 / (2 - s)
    let A := ENNReal.ofReal single ^ l
    let F := ENNReal.ofReal extra ^ l
    let C := ENNReal.ofReal base ^ l
    let R := ENNReal.ofReal premium ^ l
    (∫⁻ z, bornSupportExteriorDensity H y S z *
      weight H y X Finset.univ (Finset.univ \ W) s l z ∂gaussianGraphLaw Γ D p) ≤
      rootCost p s * (A * F) ^ 4 *
        (A ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) *
          F ^ CheckerboardPlan.leaves Γ K S S * C ^ (S.card + b) * R ^ (W ∩ K).card) := by
  intro W b l A F C R
  let _ : DecidableEq TV := LinearOrder.toDecidableEq
  have hd : D ≠ 0 := by omega
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁.le).1.le
  let c := charge (G := Γ) K X (rootCost p s) l
  obtain ⟨P, hP⟩ := CheckerboardPlan.torus_plan S K r hr hS c (rootCost p s) A F C
    (by simp [c, charge, hrX]) (charges hK _ hl)
  let E := bornSupportExteriorDensity (G := Γ) (D := D) H y S
  have hout (z z' : gaussianGraphSamples Γ D p)
      (he : ∀ v ∉ Finset.univ \ (Finset.univ \ W), z v = z' v) : E z = E z' :=
    bornSupportExteriorDensity_congr_off hd hp H y S z z' (fun v hv ↦ he v (by simpa using hv))
  have hb := plan_bound hd hp H y X s l (CheckerboardPlan.adjusted c K R)
    (fun v U hv T ht ↦ step hD hp y hHK X U v hv T ht hs hs₁) P E
    (bornSupportExteriorDensity_measurable H y S) hout
  rw [bornSupportExteriorDensity_lintegral hd hp H y S, mul_one, CheckerboardPlan.cost_adjusted,
    show Finset.univ \ (Finset.univ \ W) = W by ext; simp] at hb
  rw [← mul_assoc (_ * _ ^ 4)]
  exact hb.trans (mul_le_mul' hP le_rfl)

end PEPSProofs.ReadoutBorn.CheckerboardDirect

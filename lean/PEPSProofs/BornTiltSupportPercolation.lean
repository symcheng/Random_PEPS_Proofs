import PEPSProofs.BornTiltSupportRate
import PEPSProofs.BornTiltSupportWeights

/-! The manuscript's weights for separating measured sites from ordinary
sites in a Born-tilted connecting support. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

def bornTiltHolderExponent (s : ℝ) : ℝ := 2 / (2 - s)

def bornTiltOrdinaryCost (D p : ℕ) (s : ℝ) : ℝ≥0∞ :=
  let l := bornTiltHolderExponent s
  BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) (2 * s * l) l

def bornTiltSkippedCost (D p : ℕ) (s : ℝ) : ℝ≥0∞ :=
  BornDeletionGammaPair.optimum (p * D) (bornTiltHolderExponent s)

def bornTiltSharpCost (D p : ℕ) (s : ℝ) : ℝ≥0∞ :=
  let l := bornTiltHolderExponent s
  let q := 2 * s * l
  max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
    (BornDeletionGammaTriple.optimum D D (p * D) q l)

/-- The ordinary interior coefficient `x_s^B` of the paper. -/
def bornTiltInteriorWeight (D p : ℕ) (s : ℝ) : ℝ :=
  (bornSupportTreeMessage D p / (p : ℝ)) ^ (s / 2) *
    (bornTiltOrdinaryCost D p s).toReal ^ (bornTiltHolderExponent s)⁻¹

/-- The ordinary exterior-ring coefficient `θ^B` of the paper. -/
def bornTiltRingWeight (D p : ℕ) (s : ℝ) : ℝ :=
  (D : ℝ)⁻¹ ^ (s / 2) *
    (max (bornTiltOrdinaryCost D p s).toReal (bornTiltSkippedCost D p s).toReal) ^
      (bornTiltHolderExponent s)⁻¹

/-- The extra factor `γ^B` at measured sites. -/
def bornTiltMeasuredMultiplier (D p : ℕ) (s : ℝ) : ℝ :=
  let u := (bornTiltHolderExponent s)⁻¹
  let c := (bornTiltOrdinaryCost D p s).toReal
  let c' := (bornTiltSkippedCost D p s).toReal
  let c₁ := (bornTiltSharpCost D p s).toReal
  max (bornSupportTreeMessage D 1 ^ (s / 2) * c₁ ^ u / bornTiltInteriorWeight D p s)
    (max ((max c₁ c') ^ u / (max c c') ^ u) 1)

def bornTiltSupportPrefactor (D p : ℕ) (s : ℝ) : ℝ :=
  (8 / (p : ℝ) ^ 2) ^ (s / 2) *
    ((BornDeletionGammaPair.optimum p (bornTiltHolderExponent s)).toReal *
      (bornTiltOrdinaryCost D p s).toReal) ^ (bornTiltHolderExponent s)⁻¹

private theorem bornTiltHolderExponent_pos {s : ℝ} (hs : s < 1) :
    0 < bornTiltHolderExponent s := div_pos (by norm_num) (by linarith)

theorem bornTiltOrdinaryCost_toReal_ge_one {D p : ℕ} (hD : 0 < D) (hp : 0 < p)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hc : bornTiltOrdinaryCost D p s < ⊤) :
    1 ≤ (bornTiltOrdinaryCost D p s).toReal := by
  have hl := bornTiltHolderExponent_pos hs₁
  have hpD := Nat.mul_pos hp hD
  have hOne : (1 : ℝ≥0∞) ≤ bornTiltOrdinaryCost D p s :=
    BornDeletionGammaTriple.one_le_optimum hpD hpD hpD (by positivity) hl.le
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hc.ne hOne

theorem bornTiltInteriorWeight_pos {D p : ℕ} (hD : 0 < D) (hp : 0 < p)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hc : bornTiltOrdinaryCost D p s < ⊤) :
    0 < bornTiltInteriorWeight D p s := by
  have hTree := zero_lt_one.trans_le (one_le_bornSupportTreeMessage (Nat.cast_nonneg D) p)
  have hCost := zero_lt_one.trans_le (bornTiltOrdinaryCost_toReal_ge_one hD hp hs hs₁ hc)
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hTree (Nat.cast_pos.mpr hp)) _)
    (Real.rpow_pos_of_pos hCost _)

theorem bornTiltRingWeight_pos {D p : ℕ} (hD : 0 < D) (hp : 0 < p)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hc : bornTiltOrdinaryCost D p s < ⊤) :
    0 < bornTiltRingWeight D p s := by
  have hCost := zero_lt_one.trans_le (bornTiltOrdinaryCost_toReal_ge_one hD hp hs hs₁ hc)
  exact mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hD)) _)
    (Real.rpow_pos_of_pos (hCost.trans_le (le_max_left _ _)) _)

theorem bornTiltMeasuredMultiplier_ge_one (D p : ℕ) (s : ℝ) :
    1 ≤ bornTiltMeasuredMultiplier D p s :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem prod_measured_constants {V : Type*} [DecidableEq V]
    (S K : Finset V) (x y : ℝ) :
    (∏ i ∈ S, if i ∈ K then y else x) = x ^ (S \ K).card * y ^ (S ∩ K).card := by
  have hDiff : S \ (S ∩ K) = S \ K := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  simp only [Finset.prod_ite, Finset.prod_const, Finset.filter_not, Finset.filter_mem_eq_inter,
    hDiff, mul_comm]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The actual Born-weighted support integral has the manuscript's
percolation weights, after charging the separated measured sites. -/
theorem bornDefectSupportTerm_integral_le_percolation
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hvU : v ∉ U) (hwU : w ∉ U)
    (hHK : H ⊆ K) (hKU : K ⊆ U) (hS : S ∈ crossRatioSupports G U v w)
    (hConn : (G.induce (S : Set V)).Connected) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hc : bornTiltOrdinaryCost D p s < ⊤) (hc' : bornTiltSkippedCost D p s < ⊤)
    (hc₁ : bornTiltSharpCost D p s < ⊤)
    {r : ℕ} (hr : 0 < r) (hSep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → r ≤ G.dist i j) :
    let γ := bornTiltMeasuredMultiplier D p s
    let x := γ ^ (2 / (r : ℝ)) * bornTiltInteriorWeight D p s
    let θ := γ ^ (2 / (r : ℝ)) * bornTiltRingWeight D p s
    let C := bornTiltSupportPrefactor D p s * γ ^ (1 + 4 / (r : ℝ))
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let F := fun z : gaussianGraphSamples G D p ↦ |bornDefectSupportTerm K a U S v w z| ^ s
    Integrable F ν ∧
      (∫ z, F z ∂ν) ≤ C * (x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card) := by
  classical
  intro γ x θ C ν F
  let x₀ := bornTiltInteriorWeight D p s
  let θ₀ := bornTiltRingWeight D p s
  let C₀ := bornTiltSupportPrefactor D p s
  let l := bornTiltHolderExponent s
  let u := l⁻¹
  let t := s / 2
  let c := (bornTiltOrdinaryCost D p s).toReal
  let c' := (bornTiltSkippedCost D p s).toReal
  let c₁ := (bornTiltSharpCost D p s).toReal
  let x₁ := bornSupportTreeMessage D 1 ^ t * c₁ ^ u
  let θ₁ := (D : ℝ)⁻¹ ^ t * (max c₁ c') ^ u
  let Γ := (S.erase v).erase w
  let B := neighborhoodRing G S
  let wΓ (i : V) := if i ∈ K then x₁ else x₀
  let wB (i : V) := if i ∈ K then θ₁ else θ₀
  have hActual := bornDefectSupportTerm_integral_le_scaled
    hD hp H K y a U S v w hvw hvU hwU hHK hKU hS hConn hs hs₁ hc hc' hc₁
  have hFrac : (∫ z, F z ∂ν) ≤ C₀ * ((∏ i ∈ Γ, wΓ i) * ∏ i ∈ B, wB i) := by
    simp only [wΓ, wB, prod_measured_constants]
    have hScaled := hActual.2
    change (∫ z, F z ∂ν) ≤ C₀ *
      (x₀ ^ (Γ \ K).card * x₁ ^ (Γ ∩ K).card) *
      (θ₀ ^ (B \ K).card * θ₁ ^ (B ∩ K).card) at hScaled
    rwa [mul_assoc] at hScaled
  have hp₀ := zero_lt_one.trans hp
  have hx₀ : 0 < x₀ := bornTiltInteriorWeight_pos hD hp₀ hs hs₁ hc
  have hθ₀ : 0 < θ₀ := bornTiltRingWeight_pos hD hp₀ hs hs₁ hc
  have hγ : 1 ≤ γ := bornTiltMeasuredMultiplier_ge_one D p s
  have hC : 0 ≤ C₀ := by unfold C₀ bornTiltSupportPrefactor; positivity
  have hx₁ : 0 ≤ x₁ := mul_nonneg (Real.rpow_nonneg
    (bornSupportTreeMessage_nonneg (Nat.cast_nonneg D) _) _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hθ₁ : 0 ≤ θ₁ := by
    dsimp only [θ₁]
    exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D)) _)
      (Real.rpow_nonneg (ENNReal.toReal_nonneg.trans (le_max_left _ _)) _)
  have hxRatio : x₁ / x₀ ≤ γ := le_max_left _ _
  have hxBound : x₁ ≤ x₀ * γ := by simpa only [mul_comm] using (div_le_iff₀ hx₀).mp hxRatio
  have hCost : 0 < (max c c') ^ u :=
    Real.rpow_pos_of_pos ((zero_lt_one.trans_le (bornTiltOrdinaryCost_toReal_ge_one hD hp₀ hs hs₁ hc)).trans_le
      (le_max_left _ _)) _
  have hθRatio : (max c₁ c') ^ u / (max c c') ^ u ≤ γ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hθBound : θ₁ ≤ θ₀ * γ := by
    calc
      _ ≤ (D : ℝ)⁻¹ ^ t * (γ * (max c c') ^ u) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hCost).mp hθRatio) (by positivity)
      _ = _ := by change _ = ((D : ℝ)⁻¹ ^ t * (max c c') ^ u) * γ; ac_rfl
  have hwΓ : ∀ i ∈ Γ, 0 ≤ wΓ i ∧ wΓ i ≤ x₀ * (if i ∈ K then γ else 1) := by
    intro i _
    by_cases hi : i ∈ K <;> simp [wΓ, hi, hx₁, hxBound, hx₀.le]
  have hwB : ∀ i ∈ B, 0 ≤ wB i ∧ wB i ≤ θ₀ * (if i ∈ K then γ else 1) := by
    intro i _
    by_cases hi : i ∈ K <;> simp [wB, hi, hθ₁, hθBound, hθ₀.le]
  obtain ⟨hvS, hwS, _, _⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hΓS : Γ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro z hz hRing
    obtain ⟨_, _, hEdge⟩ := Finset.mem_biUnion.mp hRing
    exact (Finset.mem_sdiff.mp hEdge).2 hz
  have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩
  have hInsert : insert v (insert w Γ) = S := by
    dsimp only [Γ]
    rw [Finset.insert_erase hw', Finset.insert_erase hvS]
  have hW : closedSupportNeighborhood G S = insert v (insert w (Γ ∪ B)) := by
    simpa only [closedSupportNeighborhood, B, Finset.insert_union] using congrArg (· ∪ B) hInsert.symm
  have hCard : Γ.card = S.card - 2 := by
    dsimp only [Γ]
    rw [Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hvS]
    omega
  have hConnected := closedSupportNeighborhood_connected S hConn
  rw [hW] at hConnected
  have hGamma : Γ.card ≤ S.card := Finset.card_le_card hΓS
  have hPacked := bornSparseSupport_packed_product_le G Γ B K v w hvw (hSB.mono_left hΓS)
    (fun h ↦ Finset.notMem_erase v S (Finset.mem_of_mem_erase h))
    (Finset.notMem_erase w (S.erase v)) (fun h ↦ Finset.disjoint_left.mp hSB hvS h)
    (fun h ↦ Finset.disjoint_left.mp hSB hwS h) (fun h ↦ hvU (hKU h)) (fun h ↦ hwU (hKU h))
    hConnected hr hSep wΓ wB hC hx₀.le hθ₀.le hγ hwΓ hwB
  exact ⟨hActual.1, hFrac.trans (by simpa only [hCard] using hPacked)⟩

end PEPSProofs.ReadoutBorn

import PEPSProofs.ReadoutContourCountRankedCode
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The sum over ranked hole words contributes at most one factor
`1 + elementaryPolygonSeries z` per occupied cell. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

noncomputable section

private theorem tsum_relativePolygonWeights {z : ℝ} (hz : 0 ≤ z)
    (hs : Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4))) :
    Summable (fun r : RelativeBoxPolygon ↦ z ^ (2 * r.1 + 4)) ∧
    (∑' r : RelativeBoxPolygon, z ^ (2 * r.1 + 4)) = elementaryPolygonSeries z := by
  let weight (r : RelativeBoxPolygon) := z ^ (2 * r.1 + 4)
  have hFinite (n : ℕ) : Summable (fun r : PolygonWord n ↦ weight ⟨n, r⟩) := (hasSum_fintype _).summable
  have hSum (n : ℕ) : (∑' r : PolygonWord n, weight ⟨n, r⟩) =
      (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4) := by
    rw [tsum_fintype]
    simp [weight, Finset.sum_const, nsmul_eq_mul, card_polygonWord]
  have hSummable : Summable weight := (summable_sigma_of_nonneg (f := weight) (fun _ ↦ pow_nonneg hz _)).mpr
    ⟨hFinite, by simpa only [hSum] using hs⟩
  refine ⟨hSummable, ?_⟩
  change (∑' r, weight r) = elementaryPolygonSeries z
  rw [hSummable.tsum_sigma' hFinite]
  simp only [hSum, elementaryPolygonSeries]

/-- An empty option has weight one. A recorded hole also pays its fugacity. -/
def optionalPolygonWeight (z u : ℝ) (word : Option RelativeBoxPolygon) : ℝ :=
  (if word.isSome then u else 1) * z ^ optionPolygonPerimeter word

private theorem optionalPolygonWeight_nonneg {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (word : Option RelativeBoxPolygon) : 0 ≤ optionalPolygonWeight z u word := by
  unfold optionalPolygonWeight
  exact mul_nonneg (by split <;> positivity) (pow_nonneg hz _)

/-- The empty choice contributes one, and every bounded hole carries `u`. -/
theorem sum_optionalPolygonWeights_fugacity_le_of_summable {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hsum : Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)))
    (opts : Finset (Option RelativeBoxPolygon)) :
    ∑ word ∈ opts, optionalPolygonWeight z u word ≤ 1 + u * elementaryPolygonSeries z := by
  classical
  obtain ⟨hs, hG⟩ := tsum_relativePolygonWeights hz hsum
  calc
    _ ≤ ∑ word ∈ opts.eraseNone.insertNone, optionalPolygonWeight z u word := by
      rw [Finset.insertNone_eraseNone]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun word _ _ ↦
        optionalPolygonWeight_nonneg hz hu word
    _ = 1 + u * ∑ word ∈ opts.eraseNone, z ^ (2 * word.1 + 4) := by
      rw [Finset.sum_insertNone]
      simp [optionalPolygonWeight, optionPolygonPerimeter, Finset.mul_sum]
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hz _)).trans_eq hG) hu) _

/-- Any finite collection of unweighted optional words is bounded by one
plus the full elementary polygon series. -/
theorem sum_optionalPolygonWeights_le_of_summable {z : ℝ} (hz : 0 ≤ z)
    (hsum : Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)))
    (opts : Finset (Option RelativeBoxPolygon)) :
    ∑ word ∈ opts, z ^ optionPolygonPerimeter word ≤ 1 + elementaryPolygonSeries z := by
  simpa [optionalPolygonWeight] using
    sum_optionalPolygonWeights_fugacity_le_of_summable hz zero_le_one hsum opts

theorem sum_optionalPolygonWeights_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 32)
    (opts : Finset (Option RelativeBoxPolygon)) :
    ∑ word ∈ opts, z ^ optionPolygonPerimeter word ≤ 1 + elementaryPolygonSeries z :=
  sum_optionalPolygonWeights_le_of_summable hz (summable_elementaryPolygonWeights hz hz') opts

variable {w h : ℕ}

/-- The padded connected supports of a fixed size in a rectangle. -/
abbrev ConnectedBoxSupport (w h n : ℕ) :=
  {S : Finset (SquareLatticeVertex w h) // S.card = n ∧ HasCellPadding S ∧
    ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected}

noncomputable instance connectedBoxSupportFintype (w h n : ℕ) : Fintype (ConnectedBoxSupport w h n) :=
  Fintype.ofFinite _

/-- Number of bounded complementary components. Padding leaves exactly one
exterior component incident to the frame. -/
def connectedBoxSupportHoleCount {n : ℕ} (S : ConnectedBoxSupport w h n) : ℕ :=
  Nat.card (BoxEmptyComponent S.val) - 1

private theorem boxSupport_ranked_code {n : ℕ} (S : ConnectedBoxSupport w h n)
    (hw : 0 < w) (hh : 0 < h) (hG : (squareLatticeGraph w h).Connected)
    (hPer : ∀ T : Finset (SquareLatticeVertex w h), HasCellPadding T →
      boxPerimeter T = supportBoundaryCount (squareLatticeGraph w h) T)
    (encode : SimpleBoxRegion w h → BoxPolygonCode w h) (hi : Function.Injective encode)
    (hp : ∀ R, boxPerimeter R.val = 2 * (encode R).halfPerimeterExcess + 4)
    (hOrigin : ∀ R, ∃ v ∈ R.val, (∀ u ∈ R.val, toLex v ≤ toLex u) ∧ (encode R).origin = cellLowerCorner v) :
    ∃ (filled : SimpleBoxRegion w h) (code : Fin n → Option RelativeBoxPolygon),
      ValidRankedHoles (placeRelativeBoxPolygon encode) (filled.val.map toLex.toEmbedding)
        (S.val.map toLex.toEmbedding) (extendRankedCode code) ∧
      supportBoundaryCount (squareLatticeGraph w h) S.val = boxPerimeter filled.val +
        (∑ i, optionPolygonPerimeter (code i)) ∧
      (Finset.univ.filter (fun i ↦ (code i).isSome = true)).card = connectedBoxSupportHoleCount S := by
  classical
  obtain ⟨T, hCard, hPad, hConnected⟩ := S
  dsimp only
  subst n
  obtain ⟨E, hFrame⟩ := exists_boxExteriorComponent T hw hh hPad
  let : Fintype (BoxEmptyComponent T) := Fintype.ofFinite _
  obtain ⟨filled, code, hFilled, hv, hHoles, hCount⟩ :=
    exists_rankedBoxHoles_with_count T hG hConnected E hFrame encode hi hp hOrigin
  refine ⟨filled, code, hv, ?_, ?_⟩
  · have hRegion (C : BoxEmptyComponent T) :
        (complementaryRegionFinset (squareLatticeGraph w h) C : Set (SquareLatticeVertex w h)) = complementaryRegion C := by
      unfold complementaryRegionFinset
      let : Fintype ↥(complementaryRegion C) := Fintype.ofFinite _
      exact Set.coe_toFinset _
    have hFilledEq : Finset.univ \ complementaryRegionFinset (squareLatticeGraph w h) E = filled.val := by
      apply Finset.coe_injective
      rw [Finset.coe_sdiff, Finset.coe_univ, hRegion E, hFilled]
      ext v
      simp
    rw [supportBoundaryCount_eq_filled_add_holes _ _ E, hFilledEq, hPer filled.val filled.property.1, hHoles]
    congr 1
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    obtain ⟨R, hR⟩ := hole_isSimpleBoxRegion T hG hConnected E C hFrame (Finset.mem_erase.mp hC).1
    have hEq : complementaryRegionFinset (squareLatticeGraph w h) C = R.val :=
      Finset.coe_injective ((hRegion C).trans hR.symm)
    rw [hEq, hPer R.val R.property.1]
  · rw [hCount, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [connectedBoxSupportHoleCount, Nat.card_eq_fintype_card]

/-- Weighted planar support count with a factor `u` per bounded hole. -/
theorem weighted_connectedBoxSupport_fugacity_le_of_perimeter_of_summable {n : ℕ} {z u : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hG : (squareLatticeGraph w h).Connected)
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hPer : ∀ T : Finset (SquareLatticeVertex w h), HasCellPadding T →
      boxPerimeter T = supportBoundaryCount (squareLatticeGraph w h) T) :
    (∑ S : ConnectedBoxSupport w h n,
      z ^ supportBoundaryCount (squareLatticeGraph w h) S.val * u ^ connectedBoxSupportHoleCount S) ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z * (1 + u * elementaryPolygonSeries z) ^ n := by
  classical
  obtain ⟨encode, hi, hp, hOrigin⟩ := exists_injective_boxPolygonCode_first_cell (w := w) (h := h)
  have hCode (S : ConnectedBoxSupport w h n) := boxSupport_ranked_code S hw hh hG hPer encode hi hp hOrigin
  choose filled code hValid hWeight hCount using hCode
  let opts : Finset (Option RelativeBoxPolygon) := Finset.univ.biUnion (fun S ↦ Finset.univ.image (code S))
  let words : Finset (Fin n → Option RelativeBoxPolygon) := Fintype.piFinset (fun _ ↦ opts)
  let g (S : ConnectedBoxSupport w h n) := (filled S, code S)
  let allCodes := (Finset.univ : Finset (SimpleBoxRegion w h)) ×ˢ words
  let weight (X : SimpleBoxRegion w h × (Fin n → Option RelativeBoxPolygon)) :=
    z ^ boxPerimeter X.1.val * ∏ i, optionalPolygonWeight z u (X.2 i)
  have hg : Function.Injective g := by
    intro S T he
    obtain ⟨hF, hC⟩ := Prod.mk.inj he
    have hV := hValid T
    rw [← hF, ← hC] at hV
    apply Subtype.ext
    exact Finset.map_injective _ (occupied_eq_of_ranked_holes (hValid S) hV)
  have hSubset : Finset.univ.image g ⊆ allCodes := by
    intro x hx
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hSum : ∑ c ∈ words, ∏ i, optionalPolygonWeight z u (c i) =
      (∑ p ∈ opts, optionalPolygonWeight z u p) ^ n :=
    (Finset.sum_pow' opts (optionalPolygonWeight z u) n).symm
  calc
    _ = ∑ S : ConnectedBoxSupport w h n, weight (g S) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      change _ = z ^ boxPerimeter (filled S).val * ∏ i, optionalPolygonWeight z u (code S i)
      simp only [optionalPolygonWeight, Finset.prod_mul_distrib]
      rw [← Finset.prod_filter, Finset.prod_const, hCount S, Finset.prod_pow_eq_pow_sum, hWeight S, pow_add]
      ring
    _ = ∑ X ∈ Finset.univ.image g, weight X := (Finset.sum_image (fun _ _ _ _ he ↦ hg he)).symm
    _ ≤ ∑ X ∈ allCodes, weight X := Finset.sum_le_sum_of_subset_of_nonneg hSubset fun X _ _ ↦ by
      exact mul_nonneg (pow_nonneg hz _) (Finset.prod_nonneg fun i _ ↦ optionalPolygonWeight_nonneg hz hu _)
    _ = (∑ F : SimpleBoxRegion w h, z ^ boxPerimeter F.val) * (∑ p ∈ opts, optionalPolygonWeight z u p) ^ n := by
      rw [Finset.sum_product]
      simp_rw [weight, ← Finset.mul_sum, hSum, ← Finset.sum_mul]
    _ ≤ _ := mul_le_mul (weighted_simpleBoxRegion_le_of_summable hz hs)
      (pow_le_pow_left₀ (Finset.sum_nonneg fun word _ ↦ optionalPolygonWeight_nonneg hz hu word)
        (sum_optionalPolygonWeights_fugacity_le_of_summable hz hu hs opts) n)
      (pow_nonneg (Finset.sum_nonneg fun word _ ↦ optionalPolygonWeight_nonneg hz hu word) _)
      (mul_nonneg (by positivity) (elementaryPolygonSeries_nonneg hz))

/-- Perimeter weighting is the unit-fugacity case. -/
theorem weighted_connectedBoxSupport_le_of_perimeter_of_summable {n : ℕ} {z : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hG : (squareLatticeGraph w h).Connected)
    (hz : 0 ≤ z) (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hPer : ∀ T : Finset (SquareLatticeVertex w h), HasCellPadding T →
      boxPerimeter T = supportBoundaryCount (squareLatticeGraph w h) T) :
    ∑ S : ConnectedBoxSupport w h n, z ^ supportBoundaryCount (squareLatticeGraph w h) S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n := by
  simpa using weighted_connectedBoxSupport_fugacity_le_of_perimeter_of_summable hw hh hG hz
    zero_le_one hs hPer (n := n)

theorem weighted_connectedBoxSupport_le_of_perimeter {n : ℕ} {z : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hG : (squareLatticeGraph w h).Connected)
    (hz : 0 ≤ z) (hz' : z ≤ 5 / 32)
    (hPer : ∀ T : Finset (SquareLatticeVertex w h), HasCellPadding T →
      boxPerimeter T = supportBoundaryCount (squareLatticeGraph w h) T) :
    ∑ S : ConnectedBoxSupport w h n, z ^ supportBoundaryCount (squareLatticeGraph w h) S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n :=
  weighted_connectedBoxSupport_le_of_perimeter_of_summable hw hh hG hz
    (summable_elementaryPolygonWeights hz hz') hPer

end

end PEPSProofs.ReadoutBorn

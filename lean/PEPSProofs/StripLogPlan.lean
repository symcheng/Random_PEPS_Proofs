import Mathlib.Data.List.SplitLengths
import PEPSProofs.StripLogContraction
import PEPSProofs.TorusContraction

/-! Choose the cut rows of the square torus in their cyclic order. -/

open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv torusBondNetwork)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped BigOperators Matrix

namespace PEPSProofs.StripLog

/-- Each block includes one separator and at most width minus one retained rows. -/
def bandSizes (L width : ℕ) : List ℕ :=
  List.replicate (L / width) width ++ if L % width = 0 then [] else [L % width]

theorem bandSizes_sum (L width : ℕ) : (bandSizes L width).sum = L := by
  by_cases h : L % width = 0
  · simpa [bandSizes, h, Nat.mul_comm] using Nat.mod_add_div L width
  · simpa [bandSizes, h, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div L width

theorem bandSizes_length_le (L width : ℕ) : (bandSizes L width).length ≤ L / width + 1 := by
  by_cases h : L % width = 0 <;> simp [bandSizes, h]

theorem bandSizes_width {L width n : ℕ} (hw : 0 < width) (h : n ∈ bandSizes L width) :
    0 < n ∧ n ≤ width := by
  unfold bandSizes at h
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]
    exact ⟨hw, le_rfl⟩
  · by_cases hz : L % width = 0
    · simp [hz] at h
    · have he : n = L % width := by simpa only [hz, ite_false, List.mem_singleton] using h
      rw [he]
      exact ⟨Nat.pos_of_ne_zero hz, (Nat.mod_lt L hw).le⟩

def bands (L width : ℕ) : List (List (Fin L)) :=
  (bandSizes L width).splitLengths (List.finRange L)

theorem bands_flatten (L width : ℕ) : (bands L width).flatten = List.finRange L := by
  unfold bands
  apply List.flatten_splitLengths
  simp only [List.length_finRange, bandSizes_sum, le_rfl]

theorem band_width {L width : ℕ} (hw : 0 < width) {r : List (Fin L)} (hr : r ∈ bands L width) :
    r ≠ [] ∧ r.length ≤ width := by
  have hl : (bands L width).map List.length = bandSizes L width := by
    unfold bands
    apply List.map_splitLengths_length
    simp only [List.length_finRange, bandSizes_sum, le_rfl]
  have hm : r.length ∈ bandSizes L width := hl ▸ List.mem_map.mpr ⟨r, hr, rfl⟩
  obtain ⟨hpos, hle⟩ := bandSizes_width hw hm
  exact ⟨fun h ↦ by simp [h] at hpos, hle⟩

theorem bands_ne_nil {L : ℕ} (hL : 0 < L) (width : ℕ) : bands L width ≠ [] := by
  intro he
  have h := congrArg List.length (bands_flatten L width)
  simp [he] at h
  omega

/-- Remove the first row of each block. -/
def separatorLabels (L width : ℕ) : Finset (Fin L) :=
  ((bands L width).filterMap List.head?).toFinset

theorem separatorLabels_card_le (L width : ℕ) : (separatorLabels L width).card ≤ L / width + 1 := by
  unfold separatorLabels
  calc
    _ ≤ ((bands L width).filterMap List.head?).length := List.toFinset_card_le _
    _ ≤ (bands L width).length := List.length_filterMap_le _ _
    _ ≤ _ := by
      simp only [bands, List.length_splitLengths]
      exact bandSizes_length_le L width

/-- Each separator label identifies its full horizontal row. -/
def separatorSites (L width : ℕ) [NeZero L] : Finset (TorusVertex L L) :=
  Finset.univ ×ˢ (separatorLabels L width).image (ZMod.finEquiv L)

theorem separatorSites_card_le {L width : ℕ} [NeZero L] : (separatorSites L width).card ≤ L * (L / width + 1) := by
  classical
  unfold separatorSites
  rw [Finset.card_product, Finset.card_univ, ZMod.card,
    Finset.card_image_of_injective _ (ZMod.finEquiv L).injective]
  exact Nat.mul_le_mul_left _ (separatorLabels_card_le L width)

theorem mem_separatorSites_of_band {L width : ℕ} [NeZero L] {i : Fin L} {r : List (Fin L)}
    (hr : i :: r ∈ bands L width) (x : ZMod L) :
    (x, ZMod.finEquiv L i) ∈ separatorSites L width := by
  classical
  apply Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨i :: r, hr, rfl⟩)

def diagonalLeg {D : ℕ} (a : Fin D × Fin D) : ℂ := if a.1 = a.2 then 1 else 0

/-- The paired version of the inactive identity factors over its four virtual legs. -/
theorem torusPairedOperator_identity {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (M : SiteOperators (torusGraph L L) D) (v : TorusVertex L L) (hM : M v = 1)
    (q : (Fin D × Fin D) × (Fin D × Fin D) × (Fin D × Fin D) × (Fin D × Fin D)) :
    torusPairedOperator M v q = separatedTensor diagonalLeg q := by
  classical
  let f : Fin 4 → Fin D × Fin D := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  let e := torusIncidentLegEquiv v
  let x := fun i ↦ (f (e.symm i)).1
  let y := fun i ↦ (f (e.symm i)).2
  have hxy : x = y ↔ ∀ i, (f i).1 = (f i).2 := by
    constructor
    · intro h i
      simpa only [x, y, e, Equiv.symm_apply_apply] using congrFun h (e i)
    · intro h
      exact funext fun i ↦ h (e.symm i)
  have hprod : separatedTensor diagonalLeg q = ∏ i, diagonalLeg (f i) := by
    rw [Fin.prod_univ_four]
    rfl
  change M v x y = _
  rw [hM, Matrix.one_apply, hprod]
  by_cases h : ∀ i, (f i).1 = (f i).2
  · rw [ite_eq_left (hxy.mpr h)]
    simp [diagonalLeg, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right (hxy.not.mpr h), Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [diagonalLeg, hi]

variable {L : ℕ} [NeZero L] {K : Type*} [Fintype K] [DecidableEq K]

/-- Fetch the rows retained between successive separators. -/
def tailSiteRows (a : TorusVertex L L → (K × K × K × K) → ℂ) (width : ℕ) :
    List (List (ZMod L → (K × K × K × K) → ℂ)) :=
  (bands L width).map fun b ↦ b.tail.map fun i x ↦ a (x, ZMod.finEquiv L i)

/-- A torus with the specified separated rows is contracted exactly by the
independent strip sweeps. -/
theorem evaluateTorusWithSeparators_eq
    (a : TorusVertex L L → (K × K × K × K) → ℂ) (d : K → ℂ) (width : ℕ) (hw : 0 < width)
    (ha : ∀ v ∈ separatorSites L width, a v = separatedTensor d) :
    (evaluateSeparatedStrips d (tailSiteRows a width)).run.1 = torusBondNetwork a 1 1 := by
  let r := fun i : Fin L ↦ fun x ↦ a (x, ZMod.finEquiv L i)
  let cut := fun _ : ZMod L ↦ separatedTensor d
  let strips := tailSiteRows a width
  have hn : strips ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    have hb := bands_ne_nil (NeZero.pos L) width
    simp only [strips, tailSiteRows, List.length_map, List.length_nil] at hlen
    exact hb (List.length_eq_zero_iff.mp hlen)
  have hrows : strips.flatMap (cut :: ·) = (List.finRange L).map r := by
    rw [← bands_flatten L width, List.flatten_eq_flatMap, List.map_flatMap]
    simp only [strips, tailSiteRows, List.flatMap_map, id_eq]
    apply List.flatMap_congr
    intro b hb
    cases b with
    | nil => exact ((band_width hw hb).1 rfl).elim
    | cons i es =>
      have hi : cut = r i := funext fun x ↦ (ha _ (mem_separatorSites_of_band hb x)).symm
      simp only [List.tail_cons, List.map_cons, hi, r]
  calc
    _ = (strips.map (stripNetwork d)).prod := by rw [run_evaluateSeparatedStrips]
    _ = Matrix.trace (((strips.flatMap (cut :: ·)).map matrixOfRow).prod) := by
      rw [show Matrix.trace (((strips.flatMap (cut :: ·)).map matrixOfRow).prod) = _
        from trace_rows_of_separated_blocks d strips hn]
      congr 1
      apply List.map_congr_left
      intro b _
      rw [stripNetwork, torusBondNetwork_sitesOfRows]
      rfl
    _ = _ := by
      rw [hrows, torusBondNetwork_eq_trace_periodic_rows]
      rw [List.finRange, List.map_ofFn, List.map_ofFn]
      rfl

/-- Apply the separated-strip contraction to the actual doubled norm
network with the designated rows inactive. -/
theorem evaluateTorusActivityStrip_eq {D p : ℕ} [Fact (1 < L)] [Fact (2 < L)]
    (A : SiteRows (torusGraph L L) D p) (width : ℕ) (hw : 0 < width) :
    let M := activityOperators A (Finset.univ \ separatorSites L width)
    (evaluateSeparatedStrips diagonalLeg (tailSiteRows (torusPairedOperator M) width)).run.1 =
      doubleContraction M := by
  intro M
  rw [doubleContraction_eq_torusBondNetwork]
  apply evaluateTorusWithSeparators_eq _ _ _ hw
  intro v hv
  funext q
  apply torusPairedOperator_identity M v _ q
  have hnot : v ∉ Finset.univ \ separatorSites L width := fun e ↦ (Finset.mem_sdiff.mp e).2 hv
  simp [M, activityOperators, hnot]

end PEPSProofs.StripLog

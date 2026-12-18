import PEPSProofs.CheckerboardLayoutGrid

/-! Relate the integer price of an evaluated forest to the normalized torus charge. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


def cbCellMatrix (s t arms : ℕ) (rows : List Layout.Branch) (far : ℚ) :=
  Layout.mul (rows.map (cbCellBranch arms far)).sum
    (Layout.ceil (1 / endpointWeight false s t))

def cbCellScalar (s t : ℕ) (source far : ℚ) :=
  Layout.ceil (source * far / endpointWeight false s t)

/-- Definitional equality with the evaluator, including the second rounding
of the product inside the square root. -/
theorem cbCell_price_eq (s t arms : ℕ) (rows : List Layout.Branch) (source : ℚ)
    (old localCount : ℕ) :
    let far := Layout.far ^ (old - localCount)
    let u := cbCellMatrix s t arms rows far
    let v := cbCellScalar s t source far
    Layout.totalPrice s t arms (rows, source) old localCount =
      if old = 0 then Layout.mul u (Layout.ceil (Layout.centered false s t))
      else
        let (a, b) := Layout.rates false s t
        cbCellMixed a b (2 * 6 ^ (s + t)) u v := by
  rfl

theorem cbCell_normalize (s t : ℕ) (hw : 0 < (endpointWeight false s t : ℝ))
    (n : ℕ) {X : ℝ} (hX : X ≤ cbCell n) :
    X / (endpointWeight false s t : ℝ) ≤
      cbCell (Layout.mul n (Layout.ceil (1 / endpointWeight false s t))) := by
  have h := cbCell_ceil (1 / endpointWeight false s t)
  rw [Rat.cast_div, Rat.cast_one] at h
  refine (div_le_div_of_nonneg_right hX hw.le).trans ?_
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left h (cbCell_nonneg n)).trans (cbCell_mul _ _)

theorem cbCell_centered {s t n : ℕ} (hs : 0 < s) (ht : s + t < 4)
    {X : ℝ} (hX : X ≤ cbCell n) :
    (signedPrice false s t : ℝ) * X ≤ cbCell (Layout.mul n (Layout.ceil (Layout.centered false s t))) := by
  obtain ⟨_, h, he⟩ := cbCell_rates s t hs ht
  refine (mul_le_mul_of_nonneg_left hX (Rat.cast_nonneg.mpr h)).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((Rat.cast_le.mpr he).trans (cbCell_ceil _))
    (cbCell_nonneg n)).trans (cbCell_mul _ _)

theorem cbCell_signal (s t : ℕ) (hw : 0 < (endpointWeight false s t : ℝ))
    (source far : ℚ) {Y : ℝ} (hY : Y ≤ (source : ℝ) * far) :
    Y / (endpointWeight false s t : ℝ) ≤ cbCell (cbCellScalar s t source far) := by
  have h := cbCell_ceil (source * far / endpointWeight false s t)
  rw [Rat.cast_div, Rat.cast_mul] at h
  exact (div_le_div_of_nonneg_right hY hw.le).trans h

def cbLayoutFar (c : Cut (TG)) (localCount : ℕ) :=
  Layout.far ^ ((c.selected.image Prod.fst).card - 1 - localCount)

/-- Convert the two input bounds to the exact rounded price of the evaluator.
No assumption on the scalar input is needed in the singleton case. -/
theorem cbCell_price (c : Cut (TG)) (x : TV)
    (hx : x ∈ c.selectedEndpoints) (hf : (c.freshNeighbors x).Nonempty)
    (arms localCount : ℕ) (rows : List Layout.Branch) (source : ℚ)
    {X Y : ℝ} (hx0 : 0 ≤ X)
    (hX : X ≤ cbCell (rows.map (cbCellBranch arms (cbLayoutFar c localCount))).sum)
    (hY : spectators c x ≠ ∅ → Y ≤ (source : ℝ) * cbLayoutFar c localCount) :
    let w := (endpointWeight false (c.profile x).1 (c.profile x).2 : ℝ)
    cbWhiteCharge c x (X / w) (Y / w) ≤
      cbCell (Layout.totalPrice (c.profile x).1 (c.profile x).2 arms (rows, source)
        ((c.selected.image Prod.fst).card - 1) localCount) := by
  intro w
  have hs := c.selectedEndpoints_profile_pos x hx
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hu := c.profile_fresh_sum x
    rw [torus_degree_four] at hu
    have h := Finset.card_pos.mpr hf
    omega
  have hw : 0 < w := Rat.cast_pos.mpr (white_endpointWeight_pos ht.le)
  have h := cbCell_normalize _ _ hw _ hX
  have he : spectators c x = ∅ ↔ (c.selected.image Prod.fst).card - 1 = 0 := by
    rw [← Finset.card_eq_zero, spectators, Finset.card_erase_of_mem (show x ∈ c.selected.image Prod.fst from hx)]
  rw [cbCell_price_eq, cbWhiteCharge]
  by_cases hz : spectators c x = ∅
  · rw [ite_eq_left hz, ite_eq_left (he.mp hz)]
    exact cbCell_centered hs ht h
  · rw [ite_eq_right hz, ite_eq_right (mt he.mpr hz), (cbCell_rates _ _ hs ht).1]
    exact cbCell_white _ _ _ _ (div_nonneg hx0 hw.le) h (cbCell_signal _ _ hw _ _ (hY hz))

theorem cbCell_rows {ι : Type*} [Fintype ι] (row : ι → Layout.Branch)
    (rows : List Layout.Branch) (hr : rows.Perm (Finset.univ.toList.map row))
    (f : Layout.Branch → ℕ) (g : ι → ℝ) (h : ∀ i, g i ≤ cbCell (f (row i))) :
    (∑ i, g i) ≤ cbCell (rows.map f).sum := by
  classical
  have hs : (∑ i, g i) ≤ ∑ i, cbCell (f (row i)) := Finset.sum_le_sum fun i _ ↦ h i
  refine hs.trans_eq ?_
  rw [(hr.map f).sum_eq, cbCell_sum, List.map_map, List.map_map,
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

/-- One row for a fixed retained subset. The evaluator prepends each
emission, so only its multiplicity, not its index in the list, is used. -/
def cbLayoutFit (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (row : Layout.Branch) (far : ℚ) : Prop :=
  Layout.count row = J.val.card ∧
  cbArmLocalMatrix c black x J pick ≤ cbCell (Layout.matrix row) ∧
  ∃ e : Fin J.val.card → ℕ, (Layout.emissions row).Perm (List.ofFn e) ∧
    ∀ i, cbArmLocalLayer c black x J pick i ≤ cbCell (e i) * (far : ℝ)

omit [Fact (2 < L)] in
theorem cbCell_input (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (row : Layout.Branch) (far : ℚ)
    (h : cbLayoutFit c black x J pick row far) :
    cbArmLocalPrice c black x J pick / (inputDivisor c x J : ℝ) ≤
      cbCell (cbCellBranch (c.freshNeighbors x).card far row) := by
  obtain ⟨hc, hm, e, he, hs⟩ := h
  rw [inputDivisor, ← hc]
  exact cbCell_branch _ far row e he hm hs

omit [Fact (2 < L)] in
theorem cbCell_input_raw (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (row : Layout.Branch) (far : ℚ)
    (hf : 0 ≤ far) (hc : Layout.count row = J.val.card)
    (m : ℚ) (hm : cbArmLocalMatrix c black x J pick ≤ (m : ℝ))
    (hm' : Layout.matrix row = Layout.ceil m) (s : Fin J.val.card → ℚ)
    (he : (Layout.emissions row).Perm (List.ofFn fun i ↦ Layout.ceil (s i)))
    (hs : ∀ i, cbArmLocalLayer c black x J pick i ≤ (s i : ℝ) * (far : ℝ)) :
    cbLayoutFit c black x J pick row far := by
  refine ⟨hc, hm.trans ?_, (fun i ↦ Layout.ceil (s i)), he, fun i ↦ (hs i).trans ?_⟩
  · rw [hm']
    exact cbCell_ceil m
  · exact mul_le_mul_of_nonneg_right (cbCell_ceil _) (Rat.cast_nonneg.mpr hf)

/-- The two facts to extract from the forest computation before rounding
at the white root. Each retained subset may use its own deletion order. -/
def cbLayoutForest (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (localCount : ℕ) (data : List Layout.Branch × ℚ) : Prop :=
  let far := cbLayoutFar c localCount
  (∃ row : Inputs c x → Layout.Branch, data.1.Perm (Finset.univ.toList.map row) ∧
    ∀ J, ∃ pick : ∀ r : Finset TV, r.Nonempty → ↥r, cbLayoutFit c black x J pick (row J) far) ∧
  (spectators c x ≠ ∅ → cbRootScalarRatio c black x ≤ (data.2 : ℝ) * far)

theorem cbCell_forest (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (hx : x ∈ c.selectedEndpoints) (hf : (c.freshNeighbors x).Nonempty)
    (localCount : ℕ) (data : List Layout.Branch × ℚ)
    (h : cbLayoutForest c black x localCount data) :
    ∃ pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r,
      cbRootLayoutPrice c black x pick ≤ cbCell (Layout.totalPrice (c.profile x).1 (c.profile x).2
        (c.freshNeighbors x).card data ((c.selected.image Prod.fst).card - 1) localCount) := by
  obtain ⟨rows, source⟩ := data
  obtain ⟨⟨row, hr, hfit⟩, hY⟩ := h
  choose pick hp using hfit
  refine ⟨pick, cbCell_price c x hx hf _ localCount rows source
    (X := cbRootMatrixRatio c black x pick) (Y := cbRootScalarRatio c black x) ?_ ?_ hY⟩
  · exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  · exact cbCell_rows row rows hr _ _ (fun J ↦ cbCell_input c black x J (pick J) (row J) _ (hp J))

end PEPSProofs.ReadoutBorn

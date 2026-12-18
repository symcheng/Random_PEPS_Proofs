import PEPSProofs.CheckerboardWhiteGenerationMidLayouts
import PEPSProofs.CheckerboardWhiteGenerationFourTorus
import Mathlib.Data.Finset.Max

/-! A selected king component with at most 21 sites has a seam-compatible
planar lift. Its extremal endpoint has all selected neighbours in a
strict linear half-plane. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open scoped BigOperators

private theorem whiteMid_ring_box (i : Fin 8) : inOffsetBox 2 (whiteFourKingOffset i) := by
  fin_cases i <;> unfold inOffsetBox <;> decide +kernel

private theorem whiteMid_box_mono {r s : ℕ} {p : ℤ × ℤ} (h : r ≤ s) (hp : inOffsetBox r p) :
    inOffsetBox s p := by
  have hs : (r : ℤ) ≤ s := by exact_mod_cast h
  exact ⟨hp.1.trans hs, hp.2.trans hs⟩

private theorem whiteMid_box_add {r s : ℕ} {p q : ℤ × ℤ}
    (hp : inOffsetBox r p) (hq : inOffsetBox s q) : inOffsetBox (r+s) (p+q) := by
  exact ⟨by simpa using (abs_add_le p.1 q.1).trans (add_le_add hp.1 hq.1),
    by simpa using (abs_add_le p.2 q.2).trans (add_le_add hp.2 hq.2)⟩

private theorem whiteMid_torusOffset_zero {L : ℕ} (a : ZMod L × ZMod L) :
    torusOffset a 0 = a := by
  apply Prod.ext <;> simp [torusOffset]

private theorem whiteMid_torusOffset_add {L : ℕ} (a : ZMod L × ZMod L) (p q : ℤ × ℤ) :
    torusOffset (torusOffset a p) q = torusOffset a (p+q) := by
  apply Prod.ext <;> simp [torusOffset, Int.cast_add, add_assoc]

private def whiteMidAdmissibleLift {L : ℕ} (pts : Finset (ZMod L × ZMod L)) (root : ZMod L × ZMod L)
    (lifted : Finset (ℤ × ℤ)) : Prop :=
  lifted.Nonempty ∧ (∀ p ∈ lifted, inOffsetBox (2 * (lifted.card - 1)) p) ∧
    lifted.image (torusOffset root) ⊆ pts

/-- A nonempty selected component lifts to a box of radius 40. The lift
contains the follow-on endpoint of every selected king edge from its sites. -/
theorem whiteMid_closed_lift {L : ℕ} (hL : 84 < L) (pts : Finset (ZMod L × ZMod L))
    (hSmall : pts.card ≤ 21) (root : ZMod L × ZMod L) (hRoot : root ∈ pts) :
    ∃ lifted : Finset (ℤ × ℤ), lifted.Nonempty ∧
      (∀ p ∈ lifted, inOffsetBox 40 p) ∧ lifted.image (torusOffset root) ⊆ pts ∧
      ∀ p ∈ lifted, ∀ i : Fin 8, torusOffset root (p + whiteFourKingOffset i) ∈ pts →
        p + whiteFourKingOffset i ∈ lifted := by
  classical
  let candidateSizes := (Finset.range 22).filter fun n ↦
    ∃ lifted, whiteMidAdmissibleLift pts root lifted ∧ lifted.card = n
  have hOne : 1 ∈ candidateSizes := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp, {0}, ?_, Finset.card_singleton _⟩
    simp [whiteMidAdmissibleLift, inOffsetBox, whiteMid_torusOffset_zero, hRoot]
  obtain ⟨n,hN,hMax⟩ := Finset.exists_max_image candidateSizes id ⟨1,hOne⟩
  have hRange := Finset.mem_range.mp (Finset.mem_filter.mp hN).1
  obtain ⟨lifted,⟨hNe,hRadius,hImage⟩,hCardEq⟩ := (Finset.mem_filter.mp hN).2
  have hCard : lifted.card ≤ 21 := by omega
  have hBox (p : ℤ × ℤ) (hp : p ∈ lifted) : inOffsetBox 40 p :=
    whiteMid_box_mono (by omega) (hRadius p hp)
  have hInj {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, inOffsetBox 42 p) :
      (S.image (torusOffset root)).card = S.card :=
    Finset.card_image_of_injOn fun p hp q hq hEq ↦ torusOffset_inj_of_inBox hL root (hS p hp) (hS q hq) hEq
  refine ⟨lifted,hNe,hBox,hImage,?_⟩
  intro p hp i hi
  by_contra hMissing
  let q := p + whiteFourKingOffset i
  let bigger := insert q lifted
  have hPositive : 0 < lifted.card := Finset.card_pos.mpr hNe
  have hBigger : bigger.card = lifted.card + 1 := Finset.card_insert_of_notMem hMissing
  have hQ : inOffsetBox (2*lifted.card) q := by
    have h := whiteMid_box_add (hRadius p hp) (whiteMid_ring_box i)
    rwa [show 2 * (lifted.card - 1) + 2 = 2 * lifted.card by omega] at h
  have hBiggerBox (v : ℤ × ℤ) (hv : v ∈ bigger) : inOffsetBox (2*lifted.card) v := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hQ
    · exact whiteMid_box_mono (by omega) (hRadius v hv)
  have hImageBigger : bigger.image (torusOffset root) ⊆ pts := by
    rw [show bigger.image (torusOffset root) = insert (torusOffset root q) (lifted.image (torusOffset root)) by
      simp [bigger]]
    exact Finset.insert_subset_iff.mpr ⟨hi,hImage⟩
  have hCardBigger : bigger.card ≤ 21 := by
    rw [← hInj (fun v hv ↦ whiteMid_box_mono (by omega) (hBiggerBox v hv))]
    exact (Finset.card_le_card hImageBigger).trans hSmall
  have hBiggerCand : bigger.card ∈ candidateSizes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), bigger, ?_, rfl⟩
    refine ⟨⟨q,Finset.mem_insert_self _ _⟩, ?_, hImageBigger⟩
    intro v hv
    rw [hBigger, Nat.add_sub_cancel]
    exact hBiggerBox v hv
  have hContradiction : bigger.card ≤ n := hMax bigger.card hBiggerCand
  omega

private def whiteMidLinear (p : ℤ × ℤ) : ℤ := p.1 + 3 * p.2

private def whiteMidLower : Finset (Fin 8) := {2,3,4,5}

private theorem whiteMid_linear_add (p q : ℤ × ℤ) : whiteMidLinear (p+q) = whiteMidLinear p + whiteMidLinear q := by
  unfold whiteMidLinear
  change p.1 + q.1 + 3 * (p.2 + q.2) = p.1 + 3 * p.2 + (q.1 + 3 * q.2)
  ring

private theorem whiteMid_lower_iff (i : Fin 8) :
    whiteMidLinear (whiteFourKingOffset i) ≤ 0 ↔ i ∈ whiteMidLower := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
private theorem whiteMid_lower_mask (directions : Finset (Fin 8)) (hDir : directions ⊆ whiteMidLower) :
    (∑ i ∈ directions, (2 : ℕ) ^ i.val) ∈ whiteMidMasks := by
  have check : ∀ s ∈ whiteMidLower.powerset, (∑ i ∈ s, (2 : ℕ) ^ i.val) ∈ whiteMidMasks := by
    decide +kernel
  exact check directions (Finset.mem_powerset.mpr hDir)

/-- Every nonempty selection of at most 21 white torus sites has an endpoint
whose selected king neighbours form one of the checked half-plane masks. -/
theorem whiteMid_choose_torus_anchor {L : ℕ} (hL : 84 < L) (pts : Finset (ZMod L × ZMod L))
    (hNe : pts.Nonempty) (hSmall : pts.card ≤ 21) :
    ∃ a ∈ pts, whiteFourTorusMaskAt pts a ∈ whiteMidMasks := by
  obtain ⟨root,hRoot⟩ := hNe
  obtain ⟨lifted,hLift,hBox,hImage,hClosed⟩ := whiteMid_closed_lift hL pts hSmall root hRoot
  obtain ⟨p,hp,hMax⟩ := Finset.exists_max_image lifted whiteMidLinear hLift
  have hDirs : whiteFourTorusDirections pts (torusOffset root p) ⊆ whiteMidLower := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [whiteMid_torusOffset_add] at hi'
    have hBound := hMax (p + whiteFourKingOffset i) (hClosed p hp i hi')
    rw [whiteMid_linear_add] at hBound
    exact (whiteMid_lower_iff i).mp (by omega)
  exact ⟨torusOffset root p,hImage (Finset.mem_image_of_mem _ hp),whiteMid_lower_mask _ hDirs⟩

end PEPSProofs.CheckerboardWhiteGeneration

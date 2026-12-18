import PEPSProofs.ReadoutContourCountFiniteDDilationStep
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-! The (3\times3) windows of the fully traced (D=6) shape certificate.
Their centers are within coordinate distance two of the occupied support. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj
  torusHorizontalNeighbor torusVerticalNeighbor)

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Integer offsets for a square window, before reduction on the torus. -/
def readoutEightWindowOffsets (r : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-r) r ×ˢ Finset.Icc (-r) r

/-- Reduce an integer offset modulo the two side lengths. -/
def readoutEightTorusOffset {L : ℕ} (o : ℤ × ℤ) : TorusVertex L L :=
  ((o.1 : ZMod L), (o.2 : ZMod L))

private theorem readoutEightTorusOffset_sub {L : ℕ} (a b : ℤ × ℤ) :
    (readoutEightTorusOffset (a - b) : TorusVertex L L) =
      readoutEightTorusOffset a - readoutEightTorusOffset b := by
  ext <;> simp [readoutEightTorusOffset]

private theorem readoutEightWindowOffsets_sub {a b : ℤ × ℤ}
    (ha : a ∈ readoutEightWindowOffsets 1) (hb : b ∈ readoutEightWindowOffsets 1) :
    a - b ∈ readoutEightWindowOffsets 2 := by
  simp only [readoutEightWindowOffsets, Finset.mem_product, Finset.mem_Icc,
    Prod.fst_sub, Prod.snd_sub] at ha hb ⊢
  omega

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private theorem torus_neighbor_in_readoutEightWindow {v w : TorusVertex L L}
    (h : (torusGraph L L).Adj v w) :
    ∃ o ∈ readoutEightWindowOffsets 1, w = v + readoutEightTorusOffset o := by
  rw [torusGraph_adj, torusHorizontalNeighbor, torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · refine ⟨(1, 0), by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusOffset] using hx.symm
    · simpa [readoutEightTorusOffset] using hy.symm
  · refine ⟨(-1, 0), by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusOffset, sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hx
    · simpa [readoutEightTorusOffset] using hy.symm
  · refine ⟨(0, 1), by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusOffset] using hx.symm
    · simpa [readoutEightTorusOffset] using hy.symm
  · refine ⟨(0, -1), by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusOffset] using hx.symm
    · simpa [readoutEightTorusOffset, sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hy

/-- The centers of (3\times3) windows meeting the closed occupied neighborhood. -/
def readoutEightActiveWindows (S : Finset (TorusVertex L L)) : Finset (TorusVertex L L) := by
  classical
  exact Finset.univ.filter fun x ↦
    ∃ o ∈ readoutEightWindowOffsets 1,
      x + readoutEightTorusOffset o ∈ closedSupportNeighborhood (torusGraph L L) S

theorem mem_readoutEightActiveWindows_iff (S : Finset (TorusVertex L L)) (x : TorusVertex L L) :
    x ∈ readoutEightActiveWindows S ↔ ∃ o ∈ readoutEightWindowOffsets 1,
      x + readoutEightTorusOffset o ∈ closedSupportNeighborhood (torusGraph L L) S := by
  classical
  simp [readoutEightActiveWindows]

theorem subset_readoutEightActiveWindows (S : Finset (TorusVertex L L)) :
    S ⊆ readoutEightActiveWindows S := by
  intro v hv
  apply (mem_readoutEightActiveWindows_iff S v).2
  refine ⟨(0, 0), by decide, ?_⟩
  apply (mem_closedSupportNeighborhood_iff (torusGraph L L)).2
  left
  have hZero : (readoutEightTorusOffset (0, 0) : TorusVertex L L) = 0 := by
    ext <;> simp [readoutEightTorusOffset]
  simpa only [hZero, add_zero] using hv

/-- Each nonempty (3\times3) window has center in one of at most 25
translations per occupied site. This also holds across the torus seams. -/
theorem card_readoutEightActiveWindows_le (S : Finset (TorusVertex L L)) :
    (readoutEightActiveWindows S).card ≤ 25 * S.card := by
  classical
  let anchors := (S ×ˢ readoutEightWindowOffsets 2).image
    (fun p : TorusVertex L L × (ℤ × ℤ) ↦ p.1 + readoutEightTorusOffset p.2)
  have hSub : readoutEightActiveWindows S ⊆ anchors := by
    intro x hx
    obtain ⟨o, ho, hx⟩ := (mem_readoutEightActiveWindows_iff S x).1 hx
    obtain ⟨v, hv, step, hs, heq⟩ : ∃ v ∈ S, ∃ step ∈ readoutEightWindowOffsets 1,
        x + readoutEightTorusOffset o = v + readoutEightTorusOffset step := by
      rcases (mem_closedSupportNeighborhood_iff (torusGraph L L)).1 hx with hx | ⟨v, hv, hAdj⟩
      · refine ⟨_, hx, (0, 0), by decide, ?_⟩
        simp [readoutEightTorusOffset]
      · obtain ⟨step, hs, heq⟩ := torus_neighbor_in_readoutEightWindow hAdj
        exact ⟨v, hv, step, hs, heq⟩
    refine Finset.mem_image.mpr ⟨(v, step - o),
      Finset.mem_product.mpr ⟨hv, readoutEightWindowOffsets_sub hs ho⟩, ?_⟩
    change v + readoutEightTorusOffset (step - o) = x
    rw [readoutEightTorusOffset_sub, ← add_sub_assoc, ← heq, add_sub_cancel_right]
  calc
    _ ≤ anchors.card := Finset.card_le_card hSub
    _ ≤ (S ×ˢ readoutEightWindowOffsets 2).card := Finset.card_image_le
    _ = 25 * S.card := by
      rw [Finset.card_product, show (readoutEightWindowOffsets 2).card = 25 by decide, mul_comm]

end PEPSProofs.ReadoutBorn

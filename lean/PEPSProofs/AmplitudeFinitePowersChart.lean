import PEPSProofs.AmplitudeFinitePowersTorus

/-! Local half-perimeter marking. A wrapping patch is never needed in the planar rule. -/

noncomputable section

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn (neighborhoodRing neighborhoodRing_card_le)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {A U Λ : Finset (TorusVertex L L)} {h : ℕ}

/-- A horizontal and a vertical seam can both be drawn through vacant sites. -/
def FitsChart (A : Finset TV) : Prop :=
  ∃ a b : ZMod L, (∀ y, (a, y) ∉ A) ∧ (∀ x, (x, b) ∉ A)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem FitsChart.mono (hc : FitsChart A) (hu : U ⊆ A) : FitsChart U := by
  obtain ⟨a, b, ha, hb⟩ := hc
  exact ⟨a, b, fun y hy ↦ ha y (hu hy), fun x hx ↦ hb x (hu hx)⟩

omit [Fact (1 < L)] [Fact (2 < L)] in
private theorem exists_exit (P : ZMod L → Prop) {u v : ZMod L} (hu : P u) (hv : ¬ P v) :
    ∃ x, P x ∧ ¬ P (x + 1) := by
  by_contra! hn
  have hall (n : ℕ) : P (u + n) := by
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hn _ ih
  apply hv
  simpa [ZMod.natCast_zmod_val] using hall (v - u).val

omit [Fact (2 < L)] in
theorem FitsChart.subset_ring_axes (hc : FitsChart A) :
    A ⊆ (neighborhoodRing TG A).image Prod.fst ×ˢ (neighborhoodRing TG A).image Prod.snd := by
  obtain ⟨a, b, ha, hb⟩ := hc
  rintro ⟨x, y⟩ hxy
  obtain ⟨u, hu, hu'⟩ := exists_exit (fun z ↦ (x, z) ∈ A) hxy (hb x)
  obtain ⟨v, hv, hv'⟩ := exists_exit (fun z ↦ (z, y) ∈ A) hxy (ha y)
  have h₁ : (x, u + 1) ∈ neighborhoodRing TG A := Finset.mem_biUnion.mpr
    ⟨(x, u), hu, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      (TNLean.PEPS.torusGraph_adj_up x u), hu'⟩⟩
  have h₂ : (v + 1, y) ∈ neighborhoodRing TG A := Finset.mem_biUnion.mpr
    ⟨(v, y), hv, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      (TNLean.PEPS.torusGraph_adj_right v y), hv'⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, h₁, rfl⟩,
    Finset.mem_image.mpr ⟨_, h₂, rfl⟩⟩

theorem FitsChart.card_le (hc : FitsChart A) : A.card ≤ (2 * halfPerimeter A) ^ 2 := by
  apply (Finset.card_le_card hc.subset_ring_axes).trans
  rw [Finset.card_product, twice_halfPerimeter, sq]
  exact Nat.mul_le_mul (Finset.card_image_le.trans (neighborhoodRing_card_le TG A))
    (Finset.card_image_le.trans (neighborhoodRing_card_le TG A))

/-- Assign weight h to all other patches so they cannot enter the retained log. -/
def localWeight (h : ℕ) (A : Finset TV) : ℕ := by
  classical
  exact if FitsChart A then halfPerimeter A else h

omit [Fact (2 < L)] in
theorem FitsChart.weight_eq (hc : FitsChart A) (h : ℕ) :
    localWeight h A = halfPerimeter A := by
  exact ite_eq_left hc

theorem localWeight_pos (hh : 0 < h) (A : Finset TV) (hne : A.Nonempty) :
    0 < localWeight h A := by
  unfold localWeight
  split
  · rename_i hc
    obtain ⟨a, b, ha, _⟩ := hc
    exact halfPerimeter_pos (ha b) A (Finset.Subset.refl _) hne
  · exact hh

omit [Fact (2 < L)] in
theorem fitsChart_of_localWeight_lt (he : localWeight h A < h) : FitsChart A := by
  unfold localWeight at he
  split at he
  · assumption
  · exact (lt_irrefl _ he).elim

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem fitsChart_of_card_lt (hA : A.card < L) : FitsChart A := by
  have miss (f : TV → ZMod L) : ∃ a, a ∉ A.image f := by
    by_contra! hn
    have hf : A.image f = Finset.univ := Finset.eq_univ_of_forall hn
    have hl : (A.image f).card < L := Finset.card_image_le.trans_lt hA
    rw [hf, Finset.card_univ, ZMod.card] at hl
    exact (lt_irrefl _ hl).elim
  obtain ⟨a, ha⟩ := miss Prod.fst
  obtain ⟨b, hb⟩ := miss Prod.snd
  exact ⟨a, b, fun y hy ↦ ha (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
    fun x hx ↦ hb (Finset.mem_image.mpr ⟨_, hx, rfl⟩)⟩

end PEPSProofs.AmplitudeFinitePowers

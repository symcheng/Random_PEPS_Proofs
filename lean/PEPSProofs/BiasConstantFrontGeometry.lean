import PEPSProofs.BiasConstantCounts
import TNLean.PEPS.TorusTranslation

/-! The local geometry for the rooted count in `bias:thm:constant`. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_translate)

namespace PEPSProofs.BiasConstant

variable {L : ℕ}

local notation "TV" => TorusVertex L L
local notation "G" => torusGraph L L

private def frontStep (a b : ZMod L) : Prop := a + 1 = b ∨ b + 1 = a

private theorem frontStep_other {a b c : ZMod L} (h : frontStep b a) (k : frontStep b c) :
    c = a ∨ c = b + b - a := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (k.symm.trans h)
  · right
    linear_combination k - h
  · right
    linear_combination h - k
  · exact Or.inl (add_right_cancel (k.trans h.symm))

variable [NeZero L] [Fact (1 < L)]

/-- Projecting to the sum of coordinates sends each torus edge to a cycle edge. -/
private theorem frontStep_sum {v w : TV} (h : (G).Adj v w) :
    frontStep (v.1 + v.2) (w.1 + w.2) := by
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact Or.inl (by rw [add_right_comm, hx, hy])
  · exact Or.inr (by rw [add_right_comm, hx, hy])
  · exact Or.inl (by rw [add_assoc, hx, hy])
  · exact Or.inr (by rw [add_assoc, hx, hy])

/-- For side length at least four, a vertex's neighbors form an independent set. -/
theorem front_independent (hL : 4 ≤ L) {y z w : TV} (hz : (G).Adj y z) (hw : (G).Adj y w) :
    ¬ (G).Adj z w := by
  intro hzw
  have h₃ : (3 : ZMod L) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 L).mp h
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h₁ : (1 : ZMod L) ≠ 0 := one_ne_zero
  rcases frontStep_sum hz with a | a <;>
    rcases frontStep_sum hzw with b | b <;>
    rcases frontStep_sum hw.symm with c | c
  · apply h₃
    linear_combination a + b + c
  · apply h₁
    linear_combination a + b - c
  · apply h₁
    linear_combination a - b + c
  · apply h₁
    linear_combination b + c - a
  · apply h₁
    linear_combination b + c - a
  · apply h₁
    linear_combination a - b + c
  · apply h₁
    linear_combination a + b - c
  · apply h₃
    linear_combination a + b + c

/-- Translating the two edges yields their opposite edges, including the
degenerate case of two parallel steps. -/
theorem front_square {y z p : TV} (hz : (G).Adj y z) (hp : (G).Adj y p) :
    (G).Adj z (z + p - y) ∧ (G).Adj p (z + p - y) := by
  have shift {u v : TV} (h : (G).Adj y v) : (G).Adj u (u + v - y) := by
    have e : (G).Adj (y + (u - y)) (v + (u - y)) :=
      torusGraph_adj_translate (u - y).1 (u - y).2 h
    rwa [show y + (u - y) = u by abel, show v + (u - y) = u + v - y by abel] at e
  exact ⟨shift hp, by rw [add_comm z p]; exact shift hz⟩

/-- Two steps without backtracking either continue straight or reach a diagonal. -/
private theorem front_two_steps {y z m : TV} (hz : (G).Adj y z) (hm : (G).Adj z m)
    (hne : m ≠ y) : m = z + z - y ∨ (frontStep y.1 m.1 ∧ frontStep y.2 m.2) := by
  rcases hz.symm with ⟨hy, hx⟩ | ⟨hx, hy⟩ <;> rcases hm with ⟨ky, kx⟩ | ⟨kx, ky⟩
  · rcases frontStep_other hx kx with e | e
    · exact (hne (Prod.ext e (ky.symm.trans hy))).elim
    · left
      exact Prod.ext e (by change m.2 = z.2 + z.2 - y.2; rw [← ky, ← hy, add_sub_cancel_right])
  · right
    exact ⟨by rw [← kx]; exact Or.symm hx, by rw [← hy]; exact ky⟩
  · right
    exact ⟨by rw [← hx]; exact kx, by rw [← ky]; exact Or.symm hy⟩
  · rcases frontStep_other hy ky with e | e
    · exact (hne (Prod.ext (kx.symm.trans hx) e)).elim
    · left
      exact Prod.ext (by change m.1 = z.1 + z.1 - y.1; rw [← kx, ← hx, add_sub_cancel_right]) e

/-- A previously explored neighbor excludes both diagonals on its side of the center. -/
private theorem front_diagonals {y p : TV} (hp : (G).Adj y p) :
    ∃ u v : TV, ∀ m : TV, ¬ (G).Adj p m → frontStep y.1 m.1 → frontStep y.2 m.2 →
      m = u ∨ m = v := by
  rcases hp with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · let x := y.1 + y.1 - p.1
    refine ⟨(x, y.2 + 1), (x, y.2 - 1), ?_⟩
    intro m h mx my
    have e : m.1 = x :=
      (frontStep_other hx mx).resolve_left fun he ↦ h (Or.inr ⟨he.symm, hy ▸ my⟩)
    rcases my with k | k
    · exact Or.inl (Prod.ext e k.symm)
    · exact Or.inr (Prod.ext e (eq_sub_iff_add_eq.mpr k))
  · let t := y.2 + y.2 - p.2
    refine ⟨(y.1 + 1, t), (y.1 - 1, t), ?_⟩
    intro m h mx my
    have e : m.2 = t :=
      (frontStep_other hy my).resolve_left fun he ↦ h (Or.inl ⟨he.symm, hx ▸ mx⟩)
    rcases mx with k | k
    · exact Or.inl (Prod.ext k.symm e)
    · exact Or.inr (Prod.ext (eq_sub_iff_add_eq.mpr k) e)

/-- From a set of unexplored neighbors there is at most one new straight
continuation per vertex and at most two new diagonals altogether. -/
theorem front_fresh_le (_hL : 4 ≤ L) (y p : TV) (hp : (G).Adj y p) (W M : Finset TV)
    (hW : W ⊆ (G).neighborFinset y)
    (hm : ∀ m ∈ M, m ≠ y ∧ ¬ (G).Adj p m ∧ ∃ z ∈ W, (G).Adj z m) :
    M.card ≤ W.card + 2 := by
  obtain ⟨u, v, huv⟩ := front_diagonals hp
  have hs : M ⊆ W.image (fun z ↦ z + z - y) ∪ {u, v} := by
    intro m h
    obtain ⟨hne, hpm, z, hz, hzm⟩ := hm m h
    have hyz := ((G).mem_neighborFinset _ _).mp (hW hz)
    rw [Finset.mem_union]
    rcases front_two_steps hyz hzm hne with e | ⟨mx, my⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨z, hz, e.symm⟩)
    · exact Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton] using huv m hpm mx my)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_le_two))

end PEPSProofs.BiasConstant

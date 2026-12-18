import PEPSProofs.CheckerboardSevenBondOpen

/-! Translations of open strips. Overlap is allowed at the seam between the last and first strips. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow

def facing (d : Bool) : Fin 8 := if d then 6 else 2

def axes {X : Type*} (d : Bool) (x : X × X) := if d then x.swap else x

theorem strip_pixel (d : Bool) (i j : Fin 3) :
    readoutEightWindowPosition (readoutEightWindowSymmetry (facing d)
      ⟨(3 * i.val + j.val) % 9, Nat.mod_lt _ (by decide)⟩) =
      axes d ((j.val : ℤ) - 1, 1 - (i.val : ℤ)) := by
  revert d i j
  decide

omit [Fact (2 < L)] in
theorem observe_pixel {h : ℕ} (hh : h ≤ 3) (d : Bool) (S : Finset TV) (x : TV)
    (i : Fin h) (j : Fin 3) :
    observe h (CheckerboardNine.oriented S (facing d) x) j i =
      readoutEightTorusColor S (x + axes d ((j.val : ZMod L) - 1, 1 - (i.val : ZMod L))) := by
  let u : Fin 3 := ⟨i.val, i.isLt.trans_le hh⟩
  simp only [observe, CheckerboardNine.oriented, Function.comp_apply, readoutEightTorusWord,
    readoutEightTorusWindowVertex]
  rw [strip_pixel d u j]
  cases d <;> simp [readoutEightTorusOffset, axes, u]

def stripPos (d : Bool) (a : TV) (r k : ℕ) : TV :=
  a + axes d ((k : ZMod L), -(r : ZMod L))

def stripObs (h : ℕ) (d : Bool) (a : TV) (r : ℕ) (S : Finset TV) (k : ℕ) : Observation h :=
  fun i ↦ readoutEightTorusColor S (stripPos d a (r + i.val) k + axes d (-1, 1))

omit [Fact (2 < L)] in
theorem strip_observe {h : ℕ} (hh : h ≤ 3) (d : Bool) (a : TV) (r : ℕ)
    (S : Finset TV) (k : ℕ) (j : Fin 3) :
    observe h (CheckerboardNine.oriented S (facing d) (stripPos d a r k)) j =
      stripObs h d a r S (k + j.val) := by
  funext i
  rw [observe_pixel hh]
  unfold stripObs
  congr 1
  cases d <;> ext <;> simp [stripPos, axes] <;> abel

omit [Fact (2 < L)] in
theorem strip_alternates (he : 2 ∣ L) (phase : ZMod 2) (d : Bool) (a : TV) (r k : ℕ) :
    whiteSite he phase (stripPos d a r (k+1)) = !(whiteSite he phase (stripPos d a r k)) := by
  apply whiteSite_adj he phase
  cases d <;> simp [stripPos, axes, TNLean.PEPS.torusGraph_adj,
    TNLean.PEPS.torusHorizontalNeighbor, TNLean.PEPS.torusVerticalNeighbor, add_assoc]

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem strip_coords (d : Bool) (a x : TV) :
    ∃ r < L, ∃ k < L, x = stripPos d a r k + axes d (-1, 1) := by
  let z := axes d (x - a - axes d (-1, 1))
  refine ⟨(-z.2).val, (-z.2).val_lt, z.1.val, z.1.val_lt, ?_⟩
  simp only [stripPos, ZMod.natCast_zmod_val, neg_neg]
  cases d <;> ext <;> simp [z, axes] <;> abel

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem strip_cover {h : ℕ} (hh : 1 ≤ h) (d : Bool) (a x : TV) :
    ∃ j ∈ Finset.range (L / h + 1), ∃ k < L, ∃ i : Fin h,
      x = stripPos d a (h * j + i.val) k + axes d (-1, 1) := by
  obtain ⟨r, hr, k, hk, hx⟩ := strip_coords d a x
  refine ⟨r / h, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hr.le)),
    k, hk, ⟨r % h, Nat.mod_lt _ hh⟩, ?_⟩
  rw [← Nat.div_add_mod r h] at hx
  exact hx

def fitsStrips {h : ℕ} (d : Bool) (a : TV) (S : Finset TV) (z : ℕ → ℕ → Column h) :=
  ∀ j ∈ Finset.range (L / h + 1),
    follows (fun T k ↦ compatibleSet (stripObs h d a (h*j) T k)) 0 L S (z j)

omit [Fact (2 < L)] in
theorem strips_match {h : ℕ} (hh : 1 ≤ h) {d : Bool} {a : TV}
    {S T : Finset TV} {z : ℕ → ℕ → Column h} (hs : fitsStrips d a S z)
    (ht : fitsStrips d a T z) : readoutEightMatchesShape Γ (S ∪ T) S := by
  refine ⟨Finset.subset_union_left, Finset.disjoint_left.mpr ?_⟩
  intro x hx hxt
  have hz := (CheckerboardNine.color_zero S x).mpr hx
  have ho : readoutEightTorusColor T x = 1 := by
    apply (readoutEight_torusColor_eq_one_iff T x).mpr
    exact (Finset.mem_union.mp hxt).resolve_left (by
      rw [← readoutEight_torusColor_eq_one_iff, hz]
      decide)
  obtain ⟨j, hj, k, hk, i, rfl⟩ := strip_cover hh d a x
  have hs' := (Finset.mem_filter.mp (hs j hj k hk)).2 i
  have ht' := (Finset.mem_filter.mp (ht j hj k hk)).2 i
  simp only [stripObs, Nat.zero_add, hz, ho] at hs' ht'
  omega

omit [Fact (2 < L)] in
theorem strips_unique {h : ℕ} (hh : 1 ≤ h) {d : Bool} {a v : TV}
    {n : ℕ} {S T : RootedTorusSupport v n} {z : ℕ → ℕ → Column h}
    (hs : fitsStrips d a S.val z) (ht : fitsStrips d a T.val z) : S = T := by
  apply Subtype.ext
  apply readoutEight_matchingShape_unique Γ S.property.1 T.property.1
    S.property.2.2 T.property.2.2 (strips_match hh hs ht)
  rw [Finset.union_comm]
  exact strips_match hh ht hs

end PEPSProofs.ReadoutBorn.CheckerboardSeven

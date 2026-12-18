import PEPSProofs.CheckerboardNineFaces
import PEPSProofs.CheckerboardNineCenterCounts
import PEPSProofs.BiasConstantRingSum
import PEPSProofs.ReadoutDeletionEightShapePerimeter

/-! The torus face sums count the actual Euler characteristic and twice the number of exterior edges. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.BiasConstant (east north east_adj north_adj ringCost ringCost_symm ring_sum directions_sum)

def edgeBit (c j : ℤ) (a b : Fin 3) : ℤ :=
  if a = 1 then (if b = 1 then 0 else c)
  else if b = 1 then c
  else if a = 0 ∧ b = 0 then j else 0

def faceEdges (r s : ℤ) (a b c d : Fin 3) : ℤ :=
  edgeBit r s a b + edgeBit r s c d + edgeBit r s a c + edgeBit r s b d

def hit (a : Fin 3) : ℤ := if a = 1 then 1 else 0

def touches (a b c d : Fin 3) : ℤ := if a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 then 1 else 0

def compatible (a b : Fin 3) : Prop := ¬(a = 1 ∧ b = 2) ∧ ¬(a = 2 ∧ b = 1)

theorem face_formula (a b c d : Fin 3) (hab : compatible a b) (hcd : compatible c d) :
    (faceStats a b c d).1 =
      hit a + hit b + hit c + hit d + faceEdges 1 0 a b c d - 4 * touches a b c d ∧
    (faceStats a b c d).2 = faceEdges 0 1 a b c d := by
  unfold compatible at hab hcd
  revert a b c d
  decide

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem color_compatible (S : Finset TV) {x y : TV} (hxy : (Γ).Adj x y) :
    compatible (readoutEightTorusColor S x) (readoutEightTorusColor S y) := by
  simp only [compatible, readoutEight_torusColor_eq_one_iff, readoutEight_torusColor_eq_two_iff]
  constructor
  · exact fun ⟨h, h'⟩ ↦ h' ((mem_closedSupportNeighborhood_iff Γ).mpr (Or.inr ⟨x, h, hxy⟩))
  · exact fun ⟨h, h'⟩ ↦ h ((mem_closedSupportNeighborhood_iff Γ).mpr (Or.inr ⟨y, h', hxy.symm⟩))

theorem edge_cost (S : Finset TV) (r s : ℤ) (x y : TV) :
    (edgeBit r s (readoutEightTorusColor S x) (readoutEightTorusColor S y) : ℝ) =
      ringCost Γ S 0 r s x y := by
  have ho := color_zero S
  simp only [edgeBit, ringCost, Int.cast_ite, Int.cast_zero, ho,
    readoutEight_torusColor_eq_one_iff]

def squareEdges (S : Finset TV) (r s : ℤ) (x : TV) : ℤ :=
  let c := readoutEightTorusColor S
  faceEdges r s (c x) (c (east x)) (c (north x)) (c (east (north x)))

theorem sum_square_edges [Fact (2 < L)] (S : Finset TV) (r s : ℤ) :
    (∑ x, (squareEdges S r s x : ℝ)) =
      2 * supportBoundaryCount Γ S * (r : ℝ) +
      (4 * ((neighborhoodRing Γ S).card : ℝ) - supportBoundaryCount Γ S -
        supportBoundaryCount Γ (closedSupportNeighborhood Γ S)) * s := by
  let f := ringCost Γ S 0 r s
  have h₁ := directions_sum f (ringCost_symm Γ S 0 r s)
  have h₂ := ring_sum Γ S 0 (r : ℝ) (s : ℝ) torus_degree_four
  have he := edge_cost S r s
  have hcomm (x : TV) : east (north x) = north (east x) := rfl
  have hE := Equiv.sum_comp (north (L := L)) (fun x ↦ f x (east x))
  have hN := Equiv.sum_comp (east (L := L)) (fun x ↦ f x (north x))
  simp only [squareEdges, faceEdges, Int.cast_add, he, Finset.sum_add_distrib]
  simp only [f, hcomm] at h₁ hE hN ⊢
  linarith only [h₁, h₂, hE, hN]

omit [NeZero L] [Fact (1 < L)] in
theorem corner_iff (S : Finset TV) (x : TV) :
    east (north x) ∈ readoutEightTorusCorners S ↔
      x ∈ S ∨ east x ∈ S ∨ north x ∈ S ∨ east (north x) ∈ S := by
  simp only [readoutEightTorusCorners, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  change (∃ y ∈ S, ∃ i : Fin 2 × Fin 2,
    y + integerTorusProjection (i.1.val, i.2.val) = east (north x)) ↔ _
  simp only [Prod.exists, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
    ← eq_sub_iff_add_eq, and_or_left, exists_or, exists_eq_right]
  simp [east, north, integerTorusProjection, Prod.map, Prod.sub_def, or_assoc, or_left_comm, or_comm]

def squareTouch (S : Finset TV) (x : TV) : ℤ :=
  let c := readoutEightTorusColor S
  touches (c x) (c (east x)) (c (north x)) (c (east (north x)))

theorem sum_touches (S : Finset TV) :
    (∑ x, squareTouch S x) = ((readoutEightTorusCorners S).card : ℤ) := by
  let f (y : TV) : ℤ := if y ∈ readoutEightTorusCorners S then 1 else 0
  have he (x : TV) : squareTouch S x = f (east (north x)) := by
    have hi := corner_iff S x
    simp only [squareTouch, touches, f, hi, readoutEight_torusColor_eq_one_iff]
  rw [Finset.sum_congr rfl (fun x _ ↦ he x)]
  rw [Equiv.sum_comp (north (L := L)) (fun x ↦ f (east x)), Equiv.sum_comp east f]
  simp only [f, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

def squareHits (S : Finset TV) (x : TV) : ℤ :=
  let c := readoutEightTorusColor S
  hit (c x) + hit (c (east x)) + hit (c (north x)) + hit (c (east (north x)))

theorem sum_hits (S : Finset TV) : (∑ x, squareHits S x) = 4 * (S.card : ℤ) := by
  let f (x : TV) := hit (readoutEightTorusColor S x)
  have h : ∑ x, f x = (S.card : ℤ) := by
    simp only [f, hit, readoutEight_torusColor_eq_one_iff, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  change (∑ x, (f x + f (east x) + f (north x) + f (east (north x)))) = _
  simp only [Finset.sum_add_distrib]
  rw [Equiv.sum_comp north (fun x ↦ f (east x)), Equiv.sum_comp east f, Equiv.sum_comp north f, h]
  ring

theorem square_formula (S : Finset TV) (x : TV) :
    (squareStats S x).1 = squareHits S x + squareEdges S 1 0 x - 4 * squareTouch S x ∧
      (squareStats S x).2 = squareEdges S 0 1 x := by
  exact face_formula _ _ _ _ (color_compatible S (east_adj x))
    (color_compatible S (east_adj (north x)))

variable [Fact (2 < L)]

theorem sum_turn (S : Finset TV) (i : Fin 8) :
    (∑ x, (readoutEightWindowTurn (oriented S i x) : ℝ)) = -4 * readoutEightTorusEuler S := by
  refine (sum_oriented S i (fun t ↦ (t.1 : ℝ))).trans ?_
  have h x := (square_formula S x).1
  simp only [h, Int.cast_sub, Int.cast_add, Int.cast_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_square_edges, ← Int.cast_sum, sum_hits, ← Int.cast_sum, sum_touches]
  unfold readoutEightTorusEuler
  push_cast
  ring

theorem sum_outside (S : Finset TV) (i : Fin 8) :
    (∑ x, (readoutEightWindowOutsideEdges (oriented S i x) : ℝ)) =
      2 * (((Γ).induce (neighborhoodRing Γ S : Set TV)).edgeFinset.card : ℝ) := by
  refine (sum_oriented S i (fun t ↦ (t.2 : ℝ))).trans ?_
  have h x := (square_formula S x).2
  simp only [h]
  rw [sum_square_edges]
  have hp := readoutEight_ring_degree_identity Γ S torus_degree_four
  have hR := congrArg (fun n : ℕ ↦ (n : ℝ)) hp
  push_cast at hR ⊢
  linarith only [hR]

end PEPSProofs.ReadoutBorn.CheckerboardNine

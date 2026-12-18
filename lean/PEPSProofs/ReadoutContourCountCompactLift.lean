import PEPSProofs.ReadoutContourCountLift
import PEPSProofs.ReadoutContourCountPlanar

/-! A rooted planar lift with `n` sites fits in a fixed padded square
about the root. The shared box is independent of the original torus. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)
open TNLean.PEPS (TorusVertex torusGraph)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

private theorem integerWalk_span {V : Type*} {G : SimpleGraph V} (f : V → ℤ × ℤ)
    (hf : ∀ {a b}, G.Adj a b → integerSquareGraph.Adj (f a) (f b)) {a b : V} (p : G.Walk a b) :
    (f a).1 - (p.length : ℤ) ≤ (f b).1 ∧ (f b).1 ≤ (f a).1 + p.length ∧
    (f a).2 - (p.length : ℤ) ≤ (f b).2 ∧ (f b).2 ≤ (f a).2 + p.length := by
  induction p with
  | nil => simp
  | @cons a c b e p ih =>
    have he := hf e
    change ((f a).2 = (f c).2 ∧ ((f a).1 + 1 = (f c).1 ∨ (f c).1 + 1 = (f a).1)) ∨
        ((f a).1 = (f c).1 ∧ ((f a).2 + 1 = (f c).2 ∨ (f c).2 + 1 = (f a).2)) at he
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases ih with ⟨h₁, h₂, h₃, h₄⟩
    rcases he with ⟨ha, hb | hb⟩ | ⟨ha, hb | hb⟩ <;> omega

private theorem rootedPlanar_span {A : Finset (ℤ × ℤ)} (o : A)
    (hA : (integerSquareGraph.induce (A : Set (ℤ × ℤ))).Connected) (v : A) :
    0 < v.val.1 - o.val.1 + A.card ∧ v.val.1 - o.val.1 + A.card < 2 * (A.card : ℤ) ∧
    0 < v.val.2 - o.val.2 + A.card ∧ v.val.2 - o.val.2 + A.card < 2 * (A.card : ℤ) := by
  obtain ⟨p, hp⟩ := hA.exists_isPath o v
  have hLen := hp.length_lt
  change p.length < Fintype.card ↥A at hLen
  rw [Fintype.card_coe] at hLen
  obtain ⟨h₁, h₂, h₃, h₄⟩ := integerWalk_span (fun v : A ↦ v.val) (fun e ↦ e) p
  omega

/-- Recover the integer coordinate from a point of the shared padded
box. The root is placed at coordinate `(n,n)`. -/
def unpackPlanarBox (o : ℤ × ℤ) (n : ℕ) (a : SquareLatticeVertex (2 * n + 1) (2 * n + 1)) : ℤ × ℤ :=
  ((a.1.val : ℤ) + o.1 - n, (a.2.val : ℤ) + o.2 - n)

private def packPlanarBox {A : Finset (ℤ × ℤ)} (o : A)
    (hA : (integerSquareGraph.induce (A : Set (ℤ × ℤ))).Connected) (v : A) :
    SquareLatticeVertex (2 * A.card + 1) (2 * A.card + 1) :=
  let h := rootedPlanar_span o hA v
  (⟨(v.val.1 - o.val.1 + A.card).toNat, by omega⟩,
    ⟨(v.val.2 - o.val.2 + A.card).toNat, by omega⟩)

private theorem unpack_packPlanarBox {A : Finset (ℤ × ℤ)} (o : A)
    (hA : (integerSquareGraph.induce (A : Set (ℤ × ℤ))).Connected) (v : A) :
    unpackPlanarBox o.val A.card (packPlanarBox o hA v) = v.val := by
  have hs := rootedPlanar_span o hA v
  apply Prod.ext <;> simp only [unpackPlanarBox, packPlanarBox] <;> omega

private theorem unpackPlanarBox_adj_iff {o : ℤ × ℤ} {n : ℕ}
    {a b : SquareLatticeVertex (2 * n + 1) (2 * n + 1)} :
    (squareLatticeGraph _ _).Adj a b ↔ integerSquareGraph.Adj (unpackPlanarBox o n a) (unpackPlanarBox o n b) := by
  change (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)) ∨
      (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ↔
    (((a.2.val : ℤ) + o.2 - n = (b.2.val : ℤ) + o.2 - n) ∧
      ((a.1.val : ℤ) + o.1 - n + 1 = (b.1.val : ℤ) + o.1 - n ∨
        (b.1.val : ℤ) + o.1 - n + 1 = (a.1.val : ℤ) + o.1 - n)) ∨
    (((a.1.val : ℤ) + o.1 - n = (b.1.val : ℤ) + o.1 - n) ∧
      ((a.2.val : ℤ) + o.2 - n + 1 = (b.2.val : ℤ) + o.2 - n ∨
        (b.2.val : ℤ) + o.2 - n + 1 = (a.2.val : ℤ) + o.2 - n))
  simp only [Fin.ext_iff]
  omega

/-- Place the whole rooted planar support inside one padded square.
Unpacking is a left inverse and preserves its internal adjacency. -/
theorem exists_planarBox_of_rooted {A : Finset (ℤ × ℤ)} (o : A)
    (hA : (integerSquareGraph.induce (A : Set (ℤ × ℤ))).Connected) :
    ∃ B : ConnectedBoxSupport (2 * A.card + 1) (2 * A.card + 1) A.card,
      B.val.image (unpackPlanarBox o.val A.card) = A ∧
      ∃ f : A ≃ B.val, (∀ a, unpackPlanarBox o.val A.card (f a).val = a.val) ∧
        ∀ a b, (squareLatticeGraph _ _).Adj (f a).val (f b).val ↔ integerSquareGraph.Adj a.val b.val := by
  classical
  let f : A → SquareLatticeVertex (2 * A.card + 1) (2 * A.card + 1) := packPlanarBox o hA
  have hPack (v) : unpackPlanarBox o.val A.card (f v) = v.val := unpack_packPlanarBox o hA v
  have hf : Function.Injective f := fun a b he ↦ Subtype.ext ((hPack a).symm.trans
    ((congrArg (unpackPlanarBox o.val A.card) he).trans (hPack b)))
  let B := Finset.univ.image f
  have hB (v) : f v ∈ B := Finset.mem_image_of_mem f (Finset.mem_univ v)
  have hBpad : HasCellPadding B := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    have h := rootedPlanar_span o hA a
    dsimp only [f, packPlanarBox]
    omega
  have hBcard : B.card = A.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  let f' (a : A) : B := ⟨f a, hB a⟩
  have hf' : Function.Bijective f' := by
    refine ⟨fun a b he ↦ hf (congrArg Subtype.val he), ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a, rfl⟩
  have hAdj (a b : A) : (squareLatticeGraph _ _).Adj (f a) (f b) ↔ integerSquareGraph.Adj a.val b.val := by
    rw [unpackPlanarBox_adj_iff (o := o.val), hPack a, hPack b]
  let adjMap : integerSquareGraph.induce (A : Set (ℤ × ℤ)) →g
      (squareLatticeGraph (2 * A.card + 1) (2 * A.card + 1)).induce
        (B : Set (SquareLatticeVertex (2 * A.card + 1) (2 * A.card + 1))) :=
    ⟨fun a ↦ f' a, fun {a b} e ↦ (hAdj a b).mpr e⟩
  refine ⟨⟨B, hBcard, hBpad, hA.map adjMap hf'.2⟩, ?_, Equiv.ofBijective f' hf', hPack, hAdj⟩
  ext v
  constructor
  · rintro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    rw [hPack]
    exact a.property
  · intro hv
    exact Finset.mem_image.mpr ⟨f ⟨v, hv⟩, hB _, hPack _⟩

private theorem exists_planarBox_of_rooted_card {A : Finset (ℤ × ℤ)} {n : ℕ} (o : A)
    (hA : (integerSquareGraph.induce (A : Set (ℤ × ℤ))).Connected) (hCard : A.card = n) :
    ∃ B : ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
      B.val.image (unpackPlanarBox o.val n) = A ∧
      ∃ f : A ≃ B.val, (∀ a, unpackPlanarBox o.val n (f a).val = a.val) ∧
        ∀ a b, (squareLatticeGraph _ _).Adj (f a).val (f b).val ↔ integerSquareGraph.Adj a.val b.val := by
  subst n
  exact exists_planarBox_of_rooted o hA

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The sparse lift on the actual torus injects into a single padded
square of side `2*n+1`, retaining all but the previously counted seam edges. -/
theorem exists_injective_torus_box_lift_with_coordinates (root : TorusVertex L L) (n : ℕ) :
    ∃ encode : RootedTorusSupport root n → ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
      Function.Injective encode ∧ ∀ S,
        ∃ (f : S.val → ℤ × ℤ) (lift : S.val ≃ (encode S).val),
          (∀ a, integerTorusProjection (f a) = a.val) ∧ (lostIntegerLiftEdges S.val f).card * L ≤ 2 * n ∧
          (∀ a, unpackPlanarBox (root.1.val, root.2.val) n (lift a).val = f a) ∧
          ∀ a b, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj (lift a).val (lift b).val ↔
            integerSquareGraph.Adj (f a) (f b) := by
  classical
  let o : ℤ × ℤ := (root.1.val, root.2.val)
  obtain ⟨planar, hInj, hS⟩ := exists_injective_torus_lift root n
  have packed (S : RootedTorusSupport root n) :
      ∃ B : ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
        B.val.image (unpackPlanarBox o n) = planar S ∧
        ∃ f : (planar S) ≃ B.val, (∀ a, unpackPlanarBox o n (f a).val = a.val) ∧
          ∀ a b, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj (f a).val (f b).val ↔ integerSquareGraph.Adj a.val b.val := by
    obtain ⟨hRoot, hCard, hc, _⟩ := hS S
    exact exists_planarBox_of_rooted_card ⟨o, hRoot⟩ hc hCard
  choose encode hEncode fBox hCoordinates hBox using packed
  refine ⟨encode, ?_, ?_⟩
  · intro S T hEq
    apply hInj
    rw [← hEncode S, ← hEncode T, hEq]
  · intro S
    obtain ⟨_, _, _, f, hSet, hProjection, hLost⟩ := hS S
    let f' (a : S.val) : planar S := ⟨f a, hSet.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
    have hf' : Function.Bijective f' := by
      refine ⟨fun a b he ↦ Subtype.ext ((hProjection a).symm.trans
        ((congrArg (fun p : planar S ↦ integerTorusProjection p.val) he).trans (hProjection b))), ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp (hSet ▸ hv)
      exact ⟨a, Subtype.ext he⟩
    let lift := (Equiv.ofBijective f' hf').trans (fBox S)
    exact ⟨f, lift, hProjection, hLost, fun a ↦ hCoordinates S (f' a),
      fun a b ↦ hBox S (f' a) (f' b)⟩

/-- The perimeter-counting lift, obtained by forgetting the exact unpacking coordinates. -/
theorem exists_injective_torus_box_lift (root : TorusVertex L L) (n : ℕ) :
    ∃ encode : RootedTorusSupport root n → ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
      Function.Injective encode ∧ ∀ S,
        ∃ (f : S.val → ℤ × ℤ) (lift : S.val ≃ (encode S).val),
          (∀ a, integerTorusProjection (f a) = a.val) ∧ (lostIntegerLiftEdges S.val f).card * L ≤ 2 * n ∧
          ∀ a b, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj (lift a).val (lift b).val ↔
            integerSquareGraph.Adj (f a) (f b) := by
  obtain ⟨encode, hInj, hEncode⟩ := exists_injective_torus_box_lift_with_coordinates root n
  refine ⟨encode, hInj, fun S ↦ ?_⟩
  obtain ⟨f, lift, hProjection, hLost, _, hAdj⟩ := hEncode S
  exact ⟨f, lift, hProjection, hLost, hAdj⟩

end PEPSProofs.ReadoutBorn

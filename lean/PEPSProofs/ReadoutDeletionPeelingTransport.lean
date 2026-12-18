import PEPSProofs.ReadoutContourCountPeeling

/-! Transport a planar predecessor order through an injective relabeling
of the occupied support, with every predecessor count preserved. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
  {A : SimpleGraph X} {B : SimpleGraph Y} [DecidableRel A.Adj] [DecidableRel B.Adj]

omit [DecidableEq X] in
private theorem peeling_supportDegree_image (f : X → Y) (W : Finset X)
    (hinj : Set.InjOn f (W : Set X))
    (hadj : ∀ x ∈ W, ∀ y ∈ W, B.Adj (f x) (f y) ↔ A.Adj x y)
    (R : Finset X) (hR : R ⊆ W) (x : X) (hx : x ∈ W) :
    supportDegree B (R.image f) (f x) = supportDegree A R x := by
  have he : (R.image f).filter (B.Adj (f x)) = (R.filter (A.Adj x)).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨hI, hB⟩ := Finset.mem_filter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, (hadj x hx z (hR hz)).mp hB⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hz, haz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz, (hadj x hx z (hR hz)).mpr haz⟩
  rw [supportDegree, he, Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb h
    exact hinj (hR (Finset.mem_filter.mp ha).1) (hR (Finset.mem_filter.mp hb).1) h

theorem rootedPeeling_image (f : X → Y) (W : Finset X)
    (hinj : Set.InjOn f (W : Set X))
    (hadj : ∀ x ∈ W, ∀ y ∈ W, B.Adj (f x) (f y) ↔ A.Adj x y)
    {r : X} {R : Finset X} {k : ℕ} (p : RootedPeeling A r R k) (hR : R ⊆ W) :
    RootedPeeling B (f r) (R.image f) k := by
  induction p with
  | root => simpa only [Finset.image_singleton] using RootedPeeling.root (G := B) (r := f r)
  | @append R k v p hv hpos hle ih =>
      have hvW := hR (Finset.mem_insert_self v R)
      have hRW : R ⊆ W := (Finset.subset_insert v R).trans hR
      have hn : f v ∉ R.image f := by
        intro h
        obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp h
        exact hv ((hinj (hRW hu) hvW hu') ▸ hu)
      have hDegree := peeling_supportDegree_image f W hinj hadj R hRW v hvW
      rw [Finset.image_insert, ← hDegree]
      exact (ih hRW).append hn (hDegree.symm ▸ hpos) (hDegree.symm ▸ hle)

end PEPSProofs.ReadoutBorn

import PEPSProofs.CheckerboardMixedSpectatorActualWickBound

/-! Reindex the native and numbered fresh marginals by the same product. -/

open Matrix QICLean.ComplexGaussian
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (AtVertex)
open FrontierHaar (BoundaryIndex BoundarySample Endpoint boundaryAction)

private def rightFactorEquiv {I A B : Type*}
    (e : I × A ≃ I × B) (i₀ : I) (h : ∀ i a, (e (i, a)).1 = i) : A ≃ B where
  toFun a := (e (i₀, a)).2
  invFun b := (e.symm (i₀, b)).2
  left_inv a := by
    have he : (i₀, (e (i₀, a)).2) = e (i₀, a) := Prod.ext (h i₀ a).symm rfl
    exact congrArg Prod.snd ((congrArg e.symm he).trans (e.symm_apply_apply (i₀, a)))
  right_inv b := by
    have he : (e.symm (i₀, b)).1 = i₀ :=
      (h (e.symm (i₀, b)).1 (e.symm (i₀, b)).2).symm.trans (congrArg Prod.fst (e.apply_symm_apply (i₀, b)))
    have he' : (i₀, (e.symm (i₀, b)).2) = e.symm (i₀, b) := Prod.ext he.symm rfl
    exact congrArg Prod.snd ((congrArg e he').trans (e.apply_symm_apply (i₀, b)))

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev Fresh (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev Selected (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev NativeRest (c : Cut G) (x : V) (D p : ℕ) :=
  (c.OtherTracedEdge x → Fin D) ×
    (c.fullDeletion x).AugmentedRows (checkerboardSpectatorCut c x).selectedEndpoints p

abbrev CheckerboardNativeFreshBath (c : Cut G) (x : V) (D p : ℕ) :=
  Selected c x D × NativeRest c x D p

private abbrev ExteriorOld (c : Cut G) (x : V) (D : ℕ) :=
  (v : (c.fullDeletion x).UnaugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    {i : (c.fullDeletion x).ExposedAt v.val // ¬ AtVertex x i.val.val} → Fin D

abbrev CheckerboardNumberedFreshBath [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) :=
  CheckerboardSharpSlots c x H p × (BoundaryIndex (checkerboardMixedHaarList c x H hD hp) × ExteriorOld c x D)

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev Grouped (c : Cut G) (x : V) (D p : ℕ) :=
  (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p

/-- Keep the actual fresh input first and group all the native trace slots on its right. -/
abbrev checkerboardNativeFreshIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    Fresh c x D × CheckerboardNativeFreshBath c x D p ≃ Grouped c x D p :=
  (Equiv.prodAssoc _ _ _).symm.trans (checkerboardGroupedChildReadoutIndex c x hx D p)

private abbrev numberedFreshFirst (P I N X : Type*) :
    P × ((I × N) × X) ≃ I × (P × (N × X)) :=
  (((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))))

/-- Keep the fresh input first in the mixed numbered Born chart. -/
def checkerboardNumberedFreshIndex [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    Grouped c x D p ≃ Fresh c x D × CheckerboardNumberedFreshBath c x H hD hp :=
  (checkerboardMixedWickIndex c x hx H hD hp).trans (numberedFreshFirst _ _ _ _)

private theorem splitChildBoundary_old_label (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r r' : Fresh c x D) (u : c.OtherOpenEdge x → Fin D)
    (a : (c.fullDeletion x).BoundaryEdge) (ha : ¬ AtVertex x a.val) :
    (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm (r, u) a =
      (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm (r', u) a := by
  unfold Cut.splitChildBoundary
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dite_eq_right ha, dite_eq_right ha]
  rfl

private theorem native_fresh_old_virtual (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r r' : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p)
    (e : (c.fullDeletion x).BoundaryEdge) (he : ¬ AtVertex x e.val) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let g := checkerboardNativeFreshIndex c x hx D p
    let j := (d.augmentedRegisterEquiv (D := D) (p := p) S).symm
    (j (g (r, b))).1 e = (j (g (r', b))).1 e := by
  intro d S g j
  have hApply (r : Fresh c x D) :
      j (g (r, b)) = checkerboardChildReadoutIndex c x hx S ((r, b.1), b.2) :=
    (d.augmentedRegisterEquiv (D := D) (p := p) S).symm_apply_apply _
  rw [hApply r, hApply r']
  exact splitChildBoundary_old_label c x hx r r' ((c.splitOtherSelection x).symm (b.1, b.2.1)) e he

private theorem native_grouped_at_spectator (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p) (v : ChildSpectator c x)
    (e : (c.fullDeletion x).ExposedAt v.val) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let a := checkerboardNativeFreshIndex c x hx D p (r, b)
    (a.1 v).2 e = ((d.augmentedRegisterEquiv (D := D) (p := p) S).symm a).1 e.val := by
  intro d S a
  exact (congrArg (fun w : Grouped c x D p ↦ (w.1 v).2 e)
    ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)).symm

private theorem native_grouped_at_exterior (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p)
    (v : (c.fullDeletion x).UnaugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints)
    (e : (c.fullDeletion x).ExposedAt v.val) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let a := checkerboardNativeFreshIndex c x hx D p (r, b)
    a.2 v e = ((d.augmentedRegisterEquiv (D := D) (p := p) S).symm a).1 e.val := by
  intro d S a
  exact (congrArg (fun w : Grouped c x D p ↦ w.2 v e)
    ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)).symm

set_option maxHeartbeats 950000 in
private theorem moved_chart_old_rows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r r' : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p) :
    let g := checkerboardNativeFreshIndex c x hx D p
    let m := checkerboardBornMovedChart c x hx D p
    (m (g (r, b))).1 = (m (g (r', b))).1 := by
  intro g m
  funext v
  apply Prod.ext
  · rfl
  · funext i
    let d := c.fullDeletion x
    have hIncident : AtVertex v.val.val i.val.val := by
      exact (congrArg (fun w : c.Remaining ↦ AtVertex w.val i.val.val) i.property).mp
        (c.exposedEndpoint_incident i.val)
    have hOld : ¬ AtVertex x i.val.val := by
      intro hi
      have hBoth := congrArg Subtype.val
        (i.property.symm.trans (c.exposedEndpoint_eq_of_incident ⟨x, hx⟩ i.val hi))
      exact v.val.property (Finset.mem_insert.mpr (Or.inl hBoth))
    let a : d.BoundaryEdge := ⟨i.val.val,
      (Cut.boundary_after_insert c d x hx rfl i.val.val).mpr (Or.inl ⟨i.val.property, hOld⟩)⟩
    let k : d.ExposedAt v.val := ⟨a, d.exposedEndpoint_eq_of_incident v.val a hIncident⟩
    change (((g (r, b)).1 v).2 k) = (((g (r', b)).1 v).2 k)
    rw [native_grouped_at_spectator c x hx r b v k, native_grouped_at_spectator c x hx r' b v k]
    exact native_fresh_old_virtual c x hx r r' b a hOld

set_option maxHeartbeats 950000 in
private theorem numbered_fresh_bath_independent [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (r r' : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p) :
    let g := checkerboardNativeFreshIndex c x hx D p
    let e := checkerboardNumberedFreshIndex c x hx H hD hp
    (e (g (r, b))).2 = (e (g (r', b))).2 := by
  intro g e
  let a := g (r, b)
  let a' := g (r', b)
  let m := checkerboardBornMovedChart c x hx D p
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let j := checkerboardJointSharpBornIndex c x hx H D p
  let k := checkerboardMovedExteriorFreshIndex (D := D) c x hx
  have hRows : (m a).1 = (m a').1 := moved_chart_old_rows c x hx r r' b
  apply Prod.ext
  · change (j a).1 = (j a').1
    funext v
    exact congrArg (fun R ↦ (R v.val).1) hRows
  · apply Prod.ext
    · let num := checkerboardMixedRetainedIndex c x H hD hp
      change num (j a).2.1 = num (j a').2.1
      apply congrArg num
      funext v
      exact congrArg
        (keptRow (fun w : ChildSpectator c x ↦ w.val.val ∈ H)
          (fun w ↦ c.ExposedAt (c.beforeDeletion (c.fullDeletion x) x rfl w.val) → Fin D) v)
        (congrFun hRows v)
    · change (k (m a).2).2 = (k (m a').2).2
      funext v i
      change a.2 v i.val = a'.2 v i.val
      rw [native_grouped_at_exterior c x hx r b v i.val, native_grouped_at_exterior c x hx r' b v i.val]
      exact native_fresh_old_virtual c x hx r r' b i.val.val i.property

private theorem numbered_fresh_first [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (r : Fresh c x D) (b : CheckerboardNativeFreshBath c x D p) :
    (checkerboardNumberedFreshIndex c x hx H hD hp (checkerboardNativeFreshIndex c x hx D p (r, b))).1 = r := by
  let g := checkerboardGroupedChildReadoutIndex c x hx D p
  let a := checkerboardNativeFreshIndex c x hx D p (r, b)
  have h₁ := checkerboardMovedExteriorFreshIndex_readout_fresh c x hx a
  have h₂ : g.symm a = ((r, b.1), b.2) := g.symm_apply_apply _
  exact h₁.trans (congrArg (fun v ↦ v.1.1) h₂)

/-- The trace registers of the native and numbered fresh marginals are equivalent. -/
def checkerboardFreshBathEquiv [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    CheckerboardNativeFreshBath c x D p ≃ CheckerboardNumberedFreshBath c x H hD hp :=
  rightFactorEquiv ((checkerboardNativeFreshIndex c x hx D p).trans (checkerboardNumberedFreshIndex c x hx H hD hp))
    (fun _ ↦ 0) (numbered_fresh_first c x hx H hD hp)

/-- The chart change acts by identity on the entire fresh input and by
one common equivalence on the traced slots. -/
theorem checkerboardFreshIndex_eq_prodCongr [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    (checkerboardNativeFreshIndex c x hx D p).trans (checkerboardNumberedFreshIndex c x hx H hD hp) =
      (Equiv.refl (Fresh c x D)).prodCongr (checkerboardFreshBathEquiv c x hx H hD hp) := by
  apply Equiv.ext
  rintro ⟨r, b⟩
  exact Prod.ext (numbered_fresh_first c x hx H hD hp r b)
    (numbered_fresh_bath_independent c x hx H hD hp r (fun _ ↦ 0) b)

private theorem partialTrace_numberedFreshFirst {P I N X : Type*} [Fintype P] [Fintype N] [Fintype X]
    (A : Matrix (P × ((I × N) × X)) (P × ((I × N) × X)) ℂ) :
    let f := numberedFreshFirst P I N X
    partialTraceRight (partialTraceRight (partialTraceLeft A)) =
      partialTraceRight (A.submatrix f.symm f.symm) := by
  intro f
  ext i j
  simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, Fintype.sum_prod_type]
  change (∑ n : N, ∑ x : X, ∑ p : P, A (p, (i, n), x) (p, (j, n), x)) =
    ∑ p : P, ∑ n : N, ∑ x : X, A (p, (i, n), x) (p, (j, n), x)
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset P))]
  exact Finset.sum_comm

local instance (c : Cut G) (x : V) : Fintype (ExteriorOld c x D) := Fintype.ofFinite _

local instance (c : Cut G) (x : V) (H : Finset V) : Fintype (CheckerboardSharpSlots c x H p) := by
  classical
  exact Pi.instFintype

set_option maxHeartbeats 1150000 in
/-- The actual double partial trace agrees with the fresh marginal
computed by tracing all the other registers in the numbered chart. -/
theorem checkerboardGroupedChild_freshMarginal_eq_numberedTrace [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (B : Matrix (Grouped c x D p) (Grouped c x D p) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := d.augmentedRegisterEquiv (D := D) (p := p) S
    let w := checkerboardMixedWickIndex c x hx H hD hp
    let T := checkerboardChildMarginal c x hx (partialTraceRight (B.submatrix e e))
    partialTraceRight T = partialTraceRight (partialTraceRight
      (partialTraceLeft (B.submatrix w.symm w.symm))) := by
  classical
  intro d S e w T
  let g := checkerboardNativeFreshIndex c x hx D p
  let m := checkerboardNumberedFreshIndex c x hx H hD hp
  let b := checkerboardFreshBathEquiv c x hx H hD hp
  have hT : partialTraceRight T = partialTraceRight (B.submatrix g g) := by
    ext i j
    simp only [T, checkerboardChildMarginal, partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    rfl
  have he : g.trans m = (Equiv.refl (Fresh c x D)).prodCongr b :=
    checkerboardFreshIndex_eq_prodCongr c x hx H hD hp
  have hComp : m.symm ∘ Prod.map id b = g := by
    funext t
    have h := congrArg (fun f : _ ≃ _ ↦ f t) he
    change m (g t) = Prod.map id b t at h
    exact (congrArg m.symm h.symm).trans (m.symm_apply_apply (g t))
  have hReindex : partialTraceRight (B.submatrix g g) =
      partialTraceRight (B.submatrix m.symm m.symm) := by
    rw [partialTraceRight_submatrix_right b (B.submatrix m.symm m.symm),
      submatrix_submatrix, hComp]
  have hNumbered :=
    partialTrace_numberedFreshFirst (B.submatrix w.symm w.symm)
  have hCollapse :
      partialTraceRight (partialTraceRight (partialTraceLeft (B.submatrix w.symm w.symm))) =
        partialTraceRight (B.submatrix m.symm m.symm) := by
    rw [hNumbered, submatrix_submatrix]
    rfl
  exact hT.trans (hReindex.trans hCollapse.symm)

private theorem numberedBorn_partialTraces [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let B := d.groupedDensity (bornDefectRows A H h) U S
    partialTraceRight (partialTraceLeft (B.submatrix e.symm e.symm)) =
      checkerboardNumberedMixedBornMarginal c x hx A H U h hD hp := by
  intro d S e B
  unfold checkerboardNumberedMixedBornMarginal checkerboardJointSharpBornState
  ext i j
  simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply]
  rfl

set_option maxHeartbeats 900000 in
/-- The ordinary native cut reduction of the Born-defect rows has the
same fresh marginal as their numbered mixed Born compression. -/
theorem checkerboardBorn_freshMarginal_eq_cutState [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}) :
    partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState (bornDefectRows A H h) U.val)) =
      partialTraceRight (checkerboardNumberedMixedBornMarginal c x hx A H U.val h hD hp) := by
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let B := d.groupedDensity (bornDefectRows A H h) U.val S
  let g := d.augmentedRegisterEquiv (D := D) (p := p) S
  have hCut : partialTraceRight (B.submatrix g g) =
      d.cutState (bornDefectRows A H h) U.val := by
    unfold B Cut.groupedDensity
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    exact d.partialTrace_augmentedState (bornDefectRows A H h) U.val S U.property
  have hFresh := checkerboardGroupedChild_freshMarginal_eq_numberedTrace c x hx H hD hp B
  dsimp only at hFresh
  change partialTraceRight (checkerboardChildMarginal c x hx (partialTraceRight (B.submatrix g g))) = _ at hFresh
  rw [hCut] at hFresh
  exact hFresh.trans (congrArg partialTraceRight (numberedBorn_partialTraces c x hx A H U.val h hD hp))

private theorem one_matrix_eq (I : Type*) (d₁ d₂ : DecidableEq I) :
    (let _ : DecidableEq I := d₁; (1 : Matrix I I ℂ)) =
      (let _ : DecidableEq I := d₂; (1 : Matrix I I ℂ)) := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  rfl

private theorem boundaryAction_isometry {D : ℕ} (es : List (Endpoint D)) (Q : BoundarySample es) :
    (boundaryAction es Q)ᴴ * boundaryAction es Q = 1 := by
  induction es with
  | nil => simp [boundaryAction]
  | cons E es ih =>
    change ((Q.1.val ⊗ₖ boundaryAction es Q.2)ᴴ * (Q.1.val ⊗ₖ boundaryAction es Q.2)) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show Q.1.valᴴ * Q.1.val = 1 from Unitary.coe_star_mul_self Q.1,
      ih, Matrix.one_kronecker_one]
    exact one_matrix_eq (Fin E.Dim × BoundaryIndex es)
      (inferInstanceAs (DecidableEq (Fin E.Dim × BoundaryIndex es)))
      (inferInstanceAs (DecidableEq (BoundaryIndex (E :: es))))

private theorem numberedFreshTrace_invariant {P I N X : Type*}
    [Fintype P] [Fintype I] [Fintype N] [Fintype X]
    [DecidableEq P] [DecidableEq I] [DecidableEq N] [DecidableEq X]
    (U : Matrix N N ℂ) (hU : Uᴴ * U = 1)
    (A : Matrix (P × ((I × N) × X)) (P × ((I × N) × X)) ℂ) :
    let L := (1 : Matrix P P ℂ) ⊗ₖ (((1 : Matrix I I ℂ) ⊗ₖ U) ⊗ₖ (1 : Matrix X X ℂ))
    partialTraceRight (partialTraceRight (partialTraceLeft (L * A * Lᴴ))) =
      partialTraceRight (partialTraceRight (partialTraceLeft A)) := by
  intro L
  dsimp only [L]
  rw [Matrix.partialTraceLeft_kronecker_conj_of_left_isometry _ _ (by simp),
    Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp),
    Cut.fresh_marginal_invariant U hU]

set_option maxHeartbeats 1200000 in
/-- The full fresh marginal of the actual mixed-rotated Born cavity is
the fresh marginal of its unrotated numbered Born compression. -/
theorem checkerboardMixedRotatedBorn_freshMarginal_eq [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}) :
    partialTraceRight (checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U) =
      partialTraceRight (checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp) := by
  classical
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let e := checkerboardMixedWickIndex c x hx H hD hp
  let es := checkerboardMixedHaarList c x H hD hp
  let P := CheckerboardSharpSlots c x H p
  let X := ExteriorOld c x D
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  let B := d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S
  have hNative := checkerboardGroupedChild_freshMarginal_eq_numberedTrace c x hx H hD hp (M.2 U)
  change partialTraceRight (checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U) = _ at hNative
  rw [hNative, checkerboardMixedWickIndex_rotatedBorn c x hx H h hD hp Q z U]
  let W := checkerboardMixedHaarNumbering c x H hD hp Q
  have hInv := @numberedFreshTrace_invariant P (Fresh c x D) (BoundaryIndex es) X
    inferInstance inferInstance inferInstance inferInstance
    (Classical.decEq _) (Classical.decEq _) inferInstance (Classical.decEq _)
    (boundaryAction es W) (boundaryAction_isometry es W) (B.submatrix e.symm e.symm)
  exact hInv.trans (congrArg partialTraceRight (numberedBorn_partialTraces c x hx (gaussianGraphRows z)
    H U.val h hD hp))

/-- The native fresh input matrix is independent of the Born-side
spectator Haar rotations. -/
theorem checkerboardMixedRotatedBorn_freshMarginal_eq_unrotated [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}) :
    partialTraceRight (checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U) =
      partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows z) H h) U.val)) :=
  (checkerboardMixedRotatedBorn_freshMarginal_eq c x hx H h hD hp Q z U).trans
    (checkerboardBorn_freshMarginal_eq_cutState c x hx (gaussianGraphRows z) H h hD hp U).symm

end PEPSProofs.ReadoutBorn

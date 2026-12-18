import PEPSProofs.CheckerboardMixedSpectatorWickTransport

/-! Move the actual mixed Born rotation to the numbered signed probe. -/

open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (AtVertex haarListOfFn)
open FrontierHaar (Endpoint BoundaryDirection BoundaryIndex BoundarySample
  boundaryAction boundaryIdentity boundaryRotatedObservable bathLift)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction directionsEquiv)

variable {D : ℕ}

/-- Inverting the independent numbered unitaries takes the adjoint of
their tensor-product matrix action. -/
theorem checkerboardBoundaryAction_sampleInv (es : List (Endpoint D)) (Q : BoundarySample es) :
    boundaryAction es (checkerboardBoundarySampleInv es Q) = (boundaryAction es Q)ᴴ := by
  induction es with
  | nil => simp only [boundaryAction, conjTranspose_one]
  | cons E es ih =>
    change ((↑(Q.1⁻¹) : Matrix (Fin E.Dim) (Fin E.Dim) ℂ) ⊗ₖ
        boundaryAction es (checkerboardBoundarySampleInv es Q.2)) =
      ((↑Q.1 : Matrix (Fin E.Dim) (Fin E.Dim) ℂ) ⊗ₖ boundaryAction es Q.2)ᴴ
    rw [Matrix.conjTranspose_kronecker, ih]
    rfl

private theorem boundaryAction_ofFn_entry {n : ℕ} (es : Fin n → Endpoint D)
    (Q : (i : Fin n) → unitaryGroup (Fin (es i).Dim) ℂ)
    (a b : (i : Fin n) → Fin (es i).Dim) :
    boundaryAction (haarListOfFn es) (checkerboardBoundarySampleOfFn es Q)
      (numberedRowTuple es a) (numberedRowTuple es b) = ∏ i, (Q i).val (a i) (b i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change (1 : Matrix Unit Unit ℂ) () () = 1
    simp
  | succ n ih =>
    let rest (i : Fin n) := es i.succ
    let Qt (i : Fin n) := Q i.succ
    let atail (i : Fin n) := a i.succ
    let btail (i : Fin n) := b i.succ
    change ((Q 0).val ⊗ₖ boundaryAction (haarListOfFn rest) (checkerboardBoundarySampleOfFn rest Qt))
      (a 0, numberedRowTuple rest atail) (b 0, numberedRowTuple rest btail) = _
    rw [Matrix.kroneckerMap_apply, ih rest Qt atail btail, Fin.prod_univ_succ]

private theorem inverted_sampleOfFn_one {n : ℕ} (es : Fin n → Endpoint D) :
    checkerboardBoundarySampleInv (haarListOfFn es) (checkerboardBoundarySampleOfFn es (fun _ ↦ 1)) =
      boundaryIdentity (haarListOfFn es) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((1 : unitaryGroup (Fin (es 0).Dim) ℂ)⁻¹,
        checkerboardBoundarySampleInv (haarListOfFn (fun i : Fin n ↦ es i.succ))
          (checkerboardBoundarySampleOfFn (fun i : Fin n ↦ es i.succ) (fun _ ↦ 1))) = _
    rw [inv_one, ih]
    rfl

private theorem boundaryObservable_ofFn_entry {n : ℕ} (es : Fin n → Endpoint D)
    (j : (i : Fin n) → Fin ((D ^ 2 - 1) ^ (es i).selected))
    (a b : (i : Fin n) → Fin (es i).Dim) :
    boundaryRotatedObservable (haarListOfFn es) (boundaryIdentity (haarListOfFn es))
      (numberedDirectionTuple es j) (numberedRowTuple es a) (numberedRowTuple es b) =
        ∏ i, bathLift (es i).bath ((es i).observable (j i)) (a i) (b i) := by
  have h := checkerboardNumberedAdjointProbe_entry es (fun _ ↦ 1) j a b
  dsimp only at h
  rw [inverted_sampleOfFn_one] at h
  refine h.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp only [inv_one, Endpoint.rotated, OneMemClass.coe_one, star_one, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation of the lifted numbered probe rotates its spectator
factor and acts as identity on both traced registers. -/
theorem checkerboardWickBoundaryRotation_probe {P I X : Type*}
    [Fintype P] [Fintype I] [Fintype X] [DecidableEq P] [DecidableEq I] [DecidableEq X]
    (es : List (Endpoint D)) (Q : BoundarySample es) (j : BoundaryDirection es) (F : Matrix I I ℂ) :
    let L := (1 : Matrix P P ℂ) ⊗ₖ (((1 : Matrix I I ℂ) ⊗ₖ boundaryAction es Q) ⊗ₖ (1 : Matrix X X ℂ))
    let O := (1 : Matrix P P ℂ) ⊗ₖ
      ((F ⊗ₖ boundaryRotatedObservable es (boundaryIdentity es) j) ⊗ₖ (1 : Matrix X X ℂ))
    Lᴴ * O * L =
      (1 : Matrix P P ℂ) ⊗ₖ
        ((F ⊗ₖ boundaryRotatedObservable es (checkerboardBoundarySampleInv es Q) j) ⊗ₖ (1 : Matrix X X ℂ)) := by
  intro L O
  rw [FrontierHaar.boundaryRotatedObservable_eq_conj es (checkerboardBoundarySampleInv es Q),
    checkerboardBoundaryAction_sampleInv, Matrix.conjTranspose_conjTranspose]
  simp only [L, O, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Moving the numbered rotation onto the trace probe and tracing the
sharp and old exterior labels gives the same pairing on the cut. -/
theorem checkerboardWickBoundaryRotation_trace {P I X : Type*}
    [Fintype P] [Fintype I] [Fintype X] [DecidableEq P] [DecidableEq I] [DecidableEq X]
    (es : List (Endpoint D)) (Q : BoundarySample es) (j : BoundaryDirection es) (F : Matrix I I ℂ)
    (A : Matrix (P × ((I × BoundaryIndex es) × X)) (P × ((I × BoundaryIndex es) × X)) ℂ) :
    let L := (1 : Matrix P P ℂ) ⊗ₖ (((1 : Matrix I I ℂ) ⊗ₖ boundaryAction es Q) ⊗ₖ (1 : Matrix X X ℂ))
    let O := (1 : Matrix P P ℂ) ⊗ₖ
      ((F ⊗ₖ boundaryRotatedObservable es (boundaryIdentity es) j) ⊗ₖ (1 : Matrix X X ℂ))
    (L * A * Lᴴ * O).trace =
      (partialTraceRight (partialTraceLeft A) *
        (F ⊗ₖ boundaryRotatedObservable es (checkerboardBoundarySampleInv es Q) j)).trace := by
  intro L O
  rw [checkerboardTrace_move_conjugation, checkerboardWickBoundaryRotation_probe,
    ← trace_partialTraceLeft_mul, ← trace_partialTraceRight_mul]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev GroupedLabels (c : Cut G) (x : V) (D p : ℕ) :=
  (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p

private abbrev PhysicalAndVirtual (c : Cut G) (x : V) (D p : ℕ) (v : ChildSpectator c x) :=
  c.EndpointRows (c.beforeDeletion (c.fullDeletion x) x rfl v.val) D p

private def childOldSpectatorEquiv (c : Cut G) (x : V) :
    ChildSpectator c x ≃ CheckerboardOldSpectator c x where
  toFun v := ⟨c.beforeDeletion (c.fullDeletion x) x rfl v.val, v.property⟩
  invFun v := by
    have hMem : v.val.val ∈ c.selectedEndpoints.erase x :=
      Eq.mp (congrArg (fun S : Finset V ↦ v.val.val ∈ S) (checkerboardSpectatorCut_endpoints c x)) v.property
    let hNe := (Finset.mem_erase.mp hMem).1
    exact ⟨⟨v.val.val, fun h ↦ (Finset.mem_insert.mp h).elim hNe v.val.property⟩, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev mixedEndpointOrder (c : Cut G) (x : V) :
    Fin (Fintype.card (ChildSpectator c x)) ≃ ChildSpectator c x :=
  (Fintype.equivFin _).symm

private abbrev mixedEndpointFamily [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) : Fin (Fintype.card (ChildSpectator c x)) → Endpoint D :=
  checkerboardMixedHaarEndpointAt c x H hD hp ∘ mixedEndpointOrder c x

private theorem mixedHaarEndpoint_selected [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) :
    (checkerboardMixedHaarEndpointAt c x H hD hp v).selected = (c.profile v.val.val).1 := by
  unfold checkerboardMixedHaarEndpointAt
  split <;> rfl

private def mixedEndpointDirection [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) :
    (c.ExposedSelected (childOldSpectatorEquiv c x v).val → Direction D) ≃
      Fin ((D ^ 2 - 1) ^ (checkerboardMixedHaarEndpointAt c x H hD hp v).selected) :=
  let w := (childOldSpectatorEquiv c x v).val
  ((c.selectedLabelOrder w).symm.arrowCongr (Equiv.refl (Direction D))).trans <|
    (directionsEquiv D _).symm.trans <|
      finCongr (congrArg (fun k : ℕ ↦ (D ^ 2 - 1) ^ k)
        (mixedHaarEndpoint_selected c x H hD hp v).symm)

/-- Number all actual signed spectator coordinates in the same endpoint
and basis order as the mixed Haar boundary. -/
def checkerboardMixedWickDirection [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    (c.OtherSelectedEdge x → Direction D) ≃ BoundaryDirection (checkerboardMixedHaarList c x H hD hp) :=
  let toOld := (mixedEndpointOrder c x).trans (childOldSpectatorEquiv c x)
  let e := (checkerboardNativeOtherSelectedIndex c x hx).arrowCongr (Equiv.refl (Direction D))
  (e.trans (Equiv.piCurry (fun _ _ ↦ Direction D))).trans <|
    (Equiv.piCongrLeft' (fun v : CheckerboardOldSpectator c x ↦ c.ExposedSelected v.val → Direction D)
      toOld.symm).trans <|
      (Equiv.piCongrRight (fun i ↦ mixedEndpointDirection c x H hD hp (mixedEndpointOrder c x i))).trans <|
        numberedDirectionTuple (mixedEndpointFamily c x H hD hp)

private def mixedEndpointRow [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) (a : PhysicalAndVirtual c x D p v) :
    Fin (checkerboardMixedHaarEndpointAt c x H hD hp v).Dim :=
  numberedMixedOldSlot c x H hD hp v
    (keptRow (fun v : ChildSpectator c x ↦ v.val.val ∈ H)
      (fun v ↦ c.ExposedAt (c.beforeDeletion (c.fullDeletion x) x rfl v.val) → Fin D) v a)

universe uA uB

private theorem cast_cast_cancel {A B : Type uA} (h : A = B) (h' : B = A) (a : A) :
    cast h' (cast h a) = a := by
  subst B
  rfl

private theorem cast_equiv_apply_cancel {A A' : Type uA} {B B' : Type uB}
    (e : A ≃ B) (h : (A ≃ B) = (A' ≃ B')) (hA : A = A') (hB : B' = B) (a : A) :
    cast hB ((cast h e) (cast hA a)) = e a := by
  subst A'
  subst B'
  rfl

private theorem cast_bathLift_entry {E E' : Endpoint D} (h : E = E')
    (j : Fin ((D ^ 2 - 1) ^ E.selected)) (a b : Fin E.Dim) :
    bathLift E.bath (E.observable j) a b =
      bathLift E'.bath (E'.observable (cast (congrArg (fun e ↦ Fin ((D ^ 2 - 1) ^ e.selected)) h) j))
        (cast (congrArg (fun e ↦ Fin e.Dim) h) a) (cast (congrArg (fun e ↦ Fin e.Dim) h) b) := by
  subst E'
  rfl

private theorem cast_direction_eq [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x)
    (j : c.ExposedSelected (childOldSpectatorEquiv c x v).val → Direction D)
    {E' : Endpoint D} (h : checkerboardMixedHaarEndpointAt c x H hD hp v = E')
    (h' : E'.selected = (c.profile v.val.val).1) :
    cast (congrArg (fun e ↦ Fin ((D ^ 2 - 1) ^ e.selected)) h) (mixedEndpointDirection c x H hD hp v j) =
      cast (congrArg (fun k ↦ Fin ((D ^ 2 - 1) ^ k)) h'.symm)
        ((directionsEquiv D _).symm (j ∘ c.selectedLabelOrder (childOldSpectatorEquiv c x v).val)) := by
  unfold mixedEndpointDirection
  simp only [Equiv.trans_apply, finCongr_eq_equivCast, Equiv.cast_apply, cast_cast]
  rfl

private theorem mixedEndpointRow_sharp [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (a : PhysicalAndVirtual c x D p v) :
    let w := checkerboardOldSpectatorParent c x (childOldSpectatorEquiv c x v)
    let hE : checkerboardMixedHaarEndpointAt c x H hD hp v = checkerboardSharpHaarEndpointAt c hD w :=
      ite_eq_left hv
    cast (congrArg (fun e ↦ Fin e.Dim) hE) (mixedEndpointRow c x H hD hp v a) =
      checkerboardSharpEndpointNumbering c hD w a.2 := by
  intro w hE
  unfold mixedEndpointRow numberedMixedOldSlot keptRow
  simp [hv]
  exact cast_equiv_apply_cancel (checkerboardSharpEndpointNumbering c hD w) _ _ _ a.2

private theorem mixedEndpointRow_ordinary [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) (hv : v.val.val ∉ H)
    (a : PhysicalAndVirtual c x D p v) :
    let w := checkerboardOldSpectatorParent c x (childOldSpectatorEquiv c x v)
    let hE : checkerboardMixedHaarEndpointAt c x H hD hp v = c.cutHaarEndpointAt D p hp w :=
      ite_eq_right hv
    cast (congrArg (fun e ↦ Fin e.Dim) hE) (mixedEndpointRow c x H hD hp v a) =
      c.endpointNumberingAt D p hp w a := by
  intro w hE
  unfold mixedEndpointRow numberedMixedOldSlot keptRow
  simp [hv]
  exact cast_equiv_apply_cancel (c.endpointNumberingAt D p hp w) _ _ _ a

set_option maxHeartbeats 1100000 in
private theorem mixedEndpointProbe_entry [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x)
    (j : c.ExposedSelected (childOldSpectatorEquiv c x v).val → Direction D)
    (a b : PhysicalAndVirtual c x D p v) :
    let E := checkerboardMixedHaarEndpointAt c x H hD hp v
    let w := checkerboardOldSpectatorParent c x (childOldSpectatorEquiv c x v)
    bathLift E.bath (E.observable (mixedEndpointDirection c x H hD hp v j))
      (mixedEndpointRow c x H hD hp v a) (mixedEndpointRow c x H hD hp v b) =
        checkerboardNumberedMixedProbeAt c H hD hp w j a b := by
  classical
  intro E w
  unfold checkerboardNumberedMixedProbeAt
  by_cases hv : v.val.val ∈ H
  · let E' := checkerboardSharpHaarEndpointAt c hD w
    have hE : E = E' := ite_eq_left hv
    have hvw : w.val.val ∈ H := hv
    rw [ite_eq_left hvw, cast_bathLift_entry hE, cast_direction_eq c x H hD hp v j hE (h' := rfl)]
    have hRow := mixedEndpointRow_sharp c x H hD hp v hv
    dsimp only at hRow
    rw [hRow a, hRow b]
    rfl
  · let E' := c.cutHaarEndpointAt D p hp w
    have hE : E = E' := ite_eq_right hv
    have hvw : w.val.val ∉ H := hv
    rw [ite_eq_right hvw, cast_bathLift_entry hE, cast_direction_eq c x H hD hp v j hE (h' := rfl)]
    have hRow := mixedEndpointRow_ordinary c x H hD hp v hv
    dsimp only at hRow
    rw [hRow a, hRow b]
    rfl

private abbrev FreshLabels (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D

private abbrev ExteriorOld (c : Cut G) (x : V) (D : ℕ) :=
  (v : (c.fullDeletion x).UnaugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    {i : (c.fullDeletion x).ExposedAt v.val // ¬ AtVertex x i.val.val} → Fin D

/-- The full grouped chart before tracing the two identity registers. -/
def checkerboardMixedWickIndex [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    GroupedLabels c x D p ≃ CheckerboardSharpSlots c x H p ×
      ((FreshLabels c x D × BoundaryIndex (checkerboardMixedHaarList c x H hD hp)) × ExteriorOld c x D) :=
  (checkerboardJointSharpBornIndex c x hx H D p).trans
    ((Equiv.refl _).prodCongr (numberedMixedBornIndex c x hx H hD hp))

private theorem numberedWickChart_fresh [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) (a : GroupedLabels c x D p) :
    (checkerboardMixedWickIndex c x hx H hD hp a).2.1.1 =
      ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).1.1 :=
  checkerboardMovedExteriorFreshIndex_readout_fresh c x hx a

private theorem numberedWickChart_spectator [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) (a : GroupedLabels c x D p) :
    (checkerboardMixedWickIndex c x hx H hD hp a).2.1.2 =
      numberedRowTuple (mixedEndpointFamily c x H hD hp) (fun i ↦
        let v := mixedEndpointOrder c x i
        mixedEndpointRow c x H hD hp v ((checkerboardBornMovedChart c x hx D p a).1 v)) := rfl

private theorem numberedWickChart_endpointProbe [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D) (a b : GroupedLabels c x D p) :
    let es := checkerboardMixedHaarList c x H hD hp
    let e := checkerboardMixedWickIndex c x hx H hD hp
    boundaryRotatedObservable es (boundaryIdentity es) (checkerboardMixedWickDirection c x hx H hD hp j)
      (e a).2.1.2 (e b).2.1.2 =
      ∏ w, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x w)
        (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨w, i⟩))
        (checkerboardGroupedOldSpectatorRows c x hx a w)
        (checkerboardGroupedOldSpectatorRows c x hx b w) := by
  intro es e
  let toOld := (mixedEndpointOrder c x).trans (childOldSpectatorEquiv c x)
  let J (w : CheckerboardOldSpectator c x) (i : c.ExposedSelected w.val) :=
    j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨w, i⟩)
  let coords := mixedEndpointFamily c x H hD hp
  let label (i : Fin (Fintype.card (ChildSpectator c x))) :=
    mixedEndpointDirection c x H hD hp (mixedEndpointOrder c x i) (J (toOld i))
  let row (r : GroupedLabels c x D p) (i : Fin (Fintype.card (ChildSpectator c x))) :=
    let v := mixedEndpointOrder c x i
    mixedEndpointRow c x H hD hp v ((checkerboardBornMovedChart c x hx D p r).1 v)
  have ha : (e a).2.1.2 = numberedRowTuple coords (row a) := numberedWickChart_spectator c x hx H hD hp a
  have hb : (e b).2.1.2 = numberedRowTuple coords (row b) := numberedWickChart_spectator c x hx H hD hp b
  have hj : checkerboardMixedWickDirection c x hx H hD hp j = numberedDirectionTuple coords label := rfl
  rw [ha, hb, hj]
  refine (boundaryObservable_ofFn_entry coords label (row a) (row b)).trans ?_
  rw [← toOld.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact mixedEndpointProbe_entry c x H hD hp (mixedEndpointOrder c x i) (J (toOld i))
    ((checkerboardBornMovedChart c x hx D p a).1 (mixedEndpointOrder c x i))
    ((checkerboardBornMovedChart c x hx D p b).1 (mixedEndpointOrder c x i))

private def identityMatrix (I : Type*) : Matrix I I ℂ :=
  letI := Classical.decEq I
  1

private theorem identity_register_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (a a' : A) (b b' : B) :
    @ite ℂ (a = a' ∧ b = b') (Classical.propDecidable _) 1 0 =
      (1 : Matrix A A ℂ) a a' * (1 : Matrix B B ℂ) b b' := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [Matrix.one_apply, ha, hb]

set_option maxHeartbeats 1350000 in
/-- The native lifted signed probe is the fresh matrix and unrotated
numbered observable, with identity on precisely the two traced slots. -/
theorem checkerboardMixedWickIndex_probe [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (FreshLabels c x D) (FreshLabels c x D) ℂ) :
    let es := checkerboardMixedHaarList c x H hD hp
    let g := checkerboardGroupedChildReadoutIndex c x hx D p
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let O :=
      (F ⊗ₖ indexedObservable j) ⊗ₖ (1 : Matrix
        ((c.OtherTracedEdge x → Fin D) × (c.fullDeletion x).AugmentedRows S p)
        ((c.OtherTracedEdge x → Fin D) × (c.fullDeletion x).AugmentedRows S p) ℂ)
    let I₁ := identityMatrix (CheckerboardSharpSlots c x H p)
    let I₂ := identityMatrix (ExteriorOld c x D)
    (O.submatrix g.symm g.symm).submatrix e.symm e.symm =
      I₁ ⊗ₖ ((F ⊗ₖ boundaryRotatedObservable es (boundaryIdentity es)
        (checkerboardMixedWickDirection c x hx H hD hp j)) ⊗ₖ I₂) := by
  classical
  intro es g e S O I₁ I₂
  apply Matrix.ext
  intro r s
  obtain ⟨a, rfl⟩ := e.surjective r
  obtain ⟨b, rfl⟩ := e.surjective s
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hEntry := checkerboardGroupedChild_liftedProbe_entry c x hx H hD hp j F a b
  dsimp only at hEntry
  have hBath : checkerboardExteriorSharpBathEntry c x hx H a b =
      I₁ (e a).1 (e b).1 * I₂ (e a).2.2 (e b).2.2 := by
    rw [checkerboardExteriorSharpBathEntry_eq_register]
    exact @identity_register_pair _ _ (Classical.decEq _) (Classical.decEq _) (e a).1 (e b).1 (e a).2.2 (e b).2.2
  rw [show O (g.symm a) (g.symm b) = _ from hEntry, hBath,
    ← numberedWickChart_fresh c x hx H hD hp a, ← numberedWickChart_fresh c x hx H hD hp b,
    ← numberedWickChart_endpointProbe c x hx H hD hp j a b]
  simp only [Matrix.kroneckerMap_apply]
  ac_rfl

private def measuredPhysicalIdentity {X : Type*} (sharp : X → Prop) [DecidablePred sharp]
    (v : X) (a b : Fin p) : ℂ :=
  if sharp v then (1 : Matrix (Fin p) (Fin p) ℂ) a b else 1

private theorem cast_numberedEntry [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (v : ChildSpectator c x) {E E' : Endpoint D} (h : E = E')
    (N : CheckerboardEndpointHaarNumbering c x H v E p)
    (Q : checkerboardMixedSpectatorUnitary c x H D p v) (a b : Fin E.Dim) :
    (N.val Q).val a b =
      ((cast (congrArg (fun e ↦ CheckerboardEndpointHaarNumbering c x H v e p) h) N).val Q).val
        (cast (congrArg (fun e ↦ Fin e.Dim) h) a) (cast (congrArg (fun e ↦ Fin e.Dim) h) b) := by
  subst E'
  rfl

set_option maxHeartbeats 1300000 in
private theorem mixedEndpointAction_entry [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x)
    (Q : checkerboardMixedSpectatorUnitary c x H D p v) (a b : PhysicalAndVirtual c x D p v) :
    mixedBornOldRow c x H v Q a b =
      measuredPhysicalIdentity (fun w : ChildSpectator c x ↦ w.val.val ∈ H) v a.1 b.1 *
        ((checkerboardMixedHaarEndpointNumbering c x H hD hp v).val Q).val
          (mixedEndpointRow c x H hD hp v a) (mixedEndpointRow c x H hD hp v b) := by
  classical
  let w := checkerboardOldSpectatorParent c x (childOldSpectatorEquiv c x v)
  let N := checkerboardMixedHaarEndpointNumbering c x H hD hp v
  by_cases hv : v.val.val ∈ H
  · let hE : checkerboardMixedHaarEndpointAt c x H hD hp v = checkerboardSharpHaarEndpointAt c hD w :=
      ite_eq_left hv
    let e := checkerboardSharpEndpointNumbering c hD w
    let u := cast (checkerboardMixedSpectatorMarginal_sharp c x H D p v hv).choose Q
    have hN :
        (cast (congrArg (fun r ↦ CheckerboardEndpointHaarNumbering c x H v r p) hE) N).val Q =
          checkerboardUnitaryNumbering e u := by
      unfold N checkerboardMixedHaarEndpointNumbering
      simp [hv]
      erw [cast_cast_cancel]
      rfl
    have hRow := mixedEndpointRow_sharp c x H hD hp v hv
    dsimp only at hRow
    rw [cast_numberedEntry c x H v hE N Q, hN, hRow a, hRow b]
    simp only [mixedBornOldRow, measuredPhysicalIdentity, hv, dite_eq_left, ite_eq_left,
      Matrix.kroneckerMap_apply]
    change (1 : Matrix (Fin p) (Fin p) ℂ) a.1 b.1 * u.val a.2 b.2 =
      (1 : Matrix (Fin p) (Fin p) ℂ) a.1 b.1 * u.val (e.symm (e a.2)) (e.symm (e b.2))
    exact (congrArg₂ (fun r s ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a.1 b.1 * u.val r s)
      (e.symm_apply_apply a.2) (e.symm_apply_apply b.2)).symm
  · let hE : checkerboardMixedHaarEndpointAt c x H hD hp v = c.cutHaarEndpointAt D p hp w :=
      ite_eq_right hv
    let e := c.endpointNumberingAt D p hp w
    let u := cast (checkerboardMixedSpectatorMarginal_ordinary c x H D p v hv).choose Q
    have hN :
        (cast (congrArg (fun r ↦ CheckerboardEndpointHaarNumbering c x H v r p) hE) N).val Q =
          checkerboardUnitaryNumbering e u := by
      unfold N checkerboardMixedHaarEndpointNumbering
      simp [hv]
      erw [cast_cast_cancel]
      rfl
    have hRow := mixedEndpointRow_ordinary c x H hD hp v hv
    dsimp only at hRow
    rw [cast_numberedEntry c x H v hE N Q, hN, hRow a, hRow b]
    simp [mixedBornOldRow, measuredPhysicalIdentity, hv]
    change u.val a b = u.val (e.symm (e a)) (e.symm (e b))
    exact (congrArg₂ u.val (e.symm_apply_apply a) (e.symm_apply_apply b)).symm

private theorem physicalIdentity_prod {X : Type*} [Fintype X] (sharp : X → Prop) [DecidablePred sharp]
    (a b : X → Fin p) :
    ∏ v, measuredPhysicalIdentity sharp v (a v) (b v) =
      identityMatrix ({v // sharp v} → Fin p) (fun v ↦ a v.val) (fun v ↦ b v.val) := by
  classical
  by_cases hab : (fun v : {v // sharp v} ↦ a v.val) = (fun v : {v // sharp v} ↦ b v.val)
  · have h (v : X) : measuredPhysicalIdentity sharp v (a v) (b v) = 1 := by
      by_cases hv : sharp v
      · have hvEq := congrFun hab ⟨v, hv⟩
        simp [measuredPhysicalIdentity, hv, Matrix.one_apply, hvEq]
      · simp [measuredPhysicalIdentity, hv]
    simp [h, identityMatrix, Matrix.one_apply, hab]
  · have hne : ∃ v : {v // sharp v}, a v.val ≠ b v.val := by
      by_contra! h
      exact hab (funext h)
    obtain ⟨v, hv⟩ := hne
    have hZero : measuredPhysicalIdentity sharp v.val (a v.val) (b v.val) = 0 := by
      simp [measuredPhysicalIdentity, v.property, hv]
    rw [Finset.prod_eq_zero (Finset.mem_univ v.val) hZero]
    simp [identityMatrix, hab]

set_option maxHeartbeats 1250000 in
private theorem numberedWickChart_endpointAction [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (a b : GroupedLabels c x D p) :
    let es := checkerboardMixedHaarList c x H hD hp
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let g := checkerboardBornMovedChart c x hx D p
    ∏ v, mixedBornOldRow c x H v (Q v) ((g a).1 v) ((g b).1 v) =
      identityMatrix (CheckerboardSharpSlots c x H p) (e a).1 (e b).1 *
        boundaryAction es (checkerboardMixedHaarNumbering c x H hD hp Q) (e a).2.1.2 (e b).2.1.2 := by
  intro es e g
  let order := mixedEndpointOrder c x
  let E := mixedEndpointFamily c x H hD hp
  let W (i : Fin (Fintype.card (ChildSpectator c x))) :=
    (checkerboardMixedHaarEndpointNumbering c x H hD hp (order i)).val (Q (order i))
  let r (a : GroupedLabels c x D p) (i : Fin (Fintype.card (ChildSpectator c x))) :=
    mixedEndpointRow c x H hD hp (order i) ((g a).1 (order i))
  have ha : (e a).2.1.2 = numberedRowTuple E (r a) := numberedWickChart_spectator c x hx H hD hp a
  have hb : (e b).2.1.2 = numberedRowTuple E (r b) := numberedWickChart_spectator c x hx H hD hp b
  have hQ : checkerboardMixedHaarNumbering c x H hD hp Q = checkerboardBoundarySampleOfFn E W := rfl
  rw [ha, hb, hQ]
  change _ = _ * boundaryAction (haarListOfFn E) (checkerboardBoundarySampleOfFn E W)
    (numberedRowTuple E (r a)) (numberedRowTuple E (r b))
  rw [boundaryAction_ofFn_entry]
  simp_rw [mixedEndpointAction_entry c x H hD hp]
  rw [Finset.prod_mul_distrib, physicalIdentity_prod]
  congr 1
  exact (order.prod_comp (fun v ↦
    ((checkerboardMixedHaarEndpointNumbering c x H hD hp v).val (Q v)).val
      (mixedEndpointRow c x H hD hp v ((g a).1 v)) (mixedEndpointRow c x H hD hp v ((g b).1 v)))).symm

local instance (c : Cut G) (x : V) : DecidableEq (checkerboardSpectatorMovedLabels c x D) :=
  Classical.decEq _

private abbrev MovedAndExterior (c : Cut G) (x : V) (D : ℕ) :=
  checkerboardSpectatorMovedLabels c x D ×
    (c.fullDeletion x).ExteriorLabels (checkerboardSpectatorCut c x).selectedEndpoints D

private abbrev OldRows (c : Cut G) (x : V) (D p : ℕ) :=
  (v : ChildSpectator c x) → PhysicalAndVirtual c x D p v

private theorem numberedWickChart_movedIdentity [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) (a b : GroupedLabels c x D p) :
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let g := checkerboardBornMovedChart c x hx D p
    (1 : Matrix (MovedAndExterior c x D) (MovedAndExterior c x D) ℂ) (g a).2 (g b).2 =
      identityMatrix (FreshLabels c x D) (e a).2.1.1 (e b).2.1.1 *
        identityMatrix (ExteriorOld c x D) (e a).2.2 (e b).2.2 := by
  classical
  intro e g
  let m := checkerboardMovedExteriorFreshIndex (D := D) c x hx
  have hEq : (g a).2 = (g b).2 ↔ (e a).2.1.1 = (e b).2.1.1 ∧ (e a).2.2 = (e b).2.2 := by
    change (g a).2 = (g b).2 ↔ (m (g a).2).1 = (m (g b).2).1 ∧ (m (g a).2).2 = (m (g b).2).2
    rw [← Prod.ext_iff, m.apply_eq_iff_eq]
  calc
    _ = @ite ℂ ((e a).2.1.1 = (e b).2.1.1 ∧ (e a).2.2 = (e b).2.2) (Classical.propDecidable _) 1 0 := by
      by_cases h : (g a).2 = (g b).2
      · rw [Matrix.one_apply, ite_eq_left h, ite_eq_left (hEq.mp h)]
      · rw [Matrix.one_apply, ite_eq_right h, ite_eq_right (fun h' ↦ h (hEq.mpr h'))]
    _ = _ := @identity_register_pair _ _ (Classical.decEq _) (Classical.decEq _)
      (e a).2.1.1 (e b).2.1.1 (e a).2.2 (e b).2.2

set_option maxHeartbeats 1350000 in
/-- Numbering the true Born action preserves exactly its unrotated
fresh input and both identity registers. -/
theorem checkerboardMixedWickIndex_movedAction [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v) :
    let es := checkerboardMixedHaarList c x H hD hp
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let g := checkerboardBornMovedChart c x hx D p
    let L : Matrix (OldRows c x D p) (OldRows c x D p) ℂ :=
      Matrix.of fun a b ↦ ∏ v, mixedBornOldRow c x H v (Q v) (a v) (b v)
    let I := (1 : Matrix (MovedAndExterior c x D) (MovedAndExterior c x D) ℂ)
    (L ⊗ₖ I).submatrix (g ∘ e.symm) (g ∘ e.symm) =
      identityMatrix (CheckerboardSharpSlots c x H p) ⊗ₖ
        ((identityMatrix (FreshLabels c x D) ⊗ₖ
            boundaryAction es (checkerboardMixedHaarNumbering c x H hD hp Q)) ⊗ₖ
          identityMatrix (ExteriorOld c x D)) := by
  classical
  intro es e g L I
  apply Matrix.ext
  intro r s
  obtain ⟨a, rfl⟩ := e.surjective r
  obtain ⟨b, rfl⟩ := e.surjective s
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    L, Matrix.of_apply]
  have hAction := numberedWickChart_endpointAction c x hx H hD hp Q a b
  have hId := numberedWickChart_movedIdentity c x hx H hD hp a b
  dsimp only at hAction hId
  rw [hAction, show I (g a).2 (g b).2 = _ from hId]
  ac_rfl

local instance (c : Cut G) (x : V) (H : Finset V) : Fintype (CheckerboardSharpSlots c x H p) := by
  classical
  exact Pi.instFintype

local instance (c : Cut G) (x : V) : Fintype (ExteriorOld c x D) := Fintype.ofFinite _

set_option maxHeartbeats 1450000 in
/-- Moving the actual Born-side mixed action to the lifted signed probe
gives the numbered adjoint-rotated observable on the retained registers. -/
theorem checkerboardMixedWickIndex_adjointProbe [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (FreshLabels c x D) (FreshLabels c x D) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let es := checkerboardMixedHaarList c x H hD hp
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let g := checkerboardGroupedChildReadoutIndex c x hx D p
    let m := checkerboardBornMovedChart c x hx D p
    let R : Matrix (OldRows c x D p) (OldRows c x D p) ℂ :=
      Matrix.of fun a b ↦ ∏ v, mixedBornOldRow c x H v (Q v) (a v) (b v)
    let I := (1 : Matrix (MovedAndExterior c x D) (MovedAndExterior c x D) ℂ)
    let L := (R ⊗ₖ I).submatrix (m ∘ e.symm) (m ∘ e.symm)
    let O := (F ⊗ₖ indexedObservable j) ⊗ₖ (1 : Matrix
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p)
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p) ℂ)
    let P := (O.submatrix g.symm g.symm).submatrix e.symm e.symm
    Lᴴ * P * L =
      identityMatrix (CheckerboardSharpSlots c x H p) ⊗ₖ
        ((F ⊗ₖ boundaryRotatedObservable es
          (checkerboardBoundarySampleInv es (checkerboardMixedHaarNumbering c x H hD hp Q))
          (checkerboardMixedWickDirection c x hx H hD hp j)) ⊗ₖ identityMatrix (ExteriorOld c x D)) := by
  classical
  intro d S es e g m R I L O P
  have hL := checkerboardMixedWickIndex_movedAction c x hx H hD hp Q
  have hP := checkerboardMixedWickIndex_probe c x hx H hD hp j F
  change L = _ at hL
  change P = _ at hP
  rw [hL, hP]
  exact @checkerboardWickBoundaryRotation_probe D (CheckerboardSharpSlots c x H p)
    (FreshLabels c x D) (ExteriorOld c x D) inferInstance inferInstance inferInstance
    (Classical.decEq _) (Classical.decEq _) (Classical.decEq _)
    es (checkerboardMixedHaarNumbering c x H hD hp Q)
    (checkerboardMixedWickDirection c x hx H hD hp j) F

private theorem conjugation_submatrix {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (A B : Matrix I I ℂ) :
    (A * B * Aᴴ).submatrix e e =
      A.submatrix e e * B.submatrix e e * (A.submatrix e e)ᴴ := by
  rw [← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.conjTranspose_submatrix]

set_option maxHeartbeats 1500000 in
/-- In the numbered Wick chart the actual Born-side mixed rotation is
the boundary action of the numbered native Haar draw. -/
theorem checkerboardMixedWickIndex_rotatedBorn [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let es := checkerboardMixedHaarList c x H hD hp
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let L := identityMatrix (CheckerboardSharpSlots c x H p) ⊗ₖ
      ((identityMatrix (FreshLabels c x D) ⊗ₖ boundaryAction es (checkerboardMixedHaarNumbering c x H hD hp Q)) ⊗ₖ
        identityMatrix (ExteriorOld c x D))
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    let B := d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S
    (M.2 U).submatrix e.symm e.symm = L * B.submatrix e.symm e.symm * Lᴴ := by
  classical
  intro d S es e L M B
  let g := checkerboardBornMovedChart c x hx D p
  let w := e.symm.trans g
  let J := (1 : Matrix (MovedAndExterior c x D) (MovedAndExterior c x D) ℂ)
  let R : Matrix (OldRows c x D p) (OldRows c x D p) ℂ :=
    Matrix.of fun a b ↦ ∏ v, mixedBornOldRow c x H v (Q v) (a v) (b v)
  let R₀ := d.familyMatrix S (fun v ↦ (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val) ⊗ₖ
    (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
  have hM : M.2 U = R₀ * B * R₀ᴴ := rfl
  have hSite (v : ChildSpectator c x) :
      (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val =
        c.spectatorLift d x hx rfl v.val (mixedBornOldRow c x H v (Q v)) := by
    unfold mixedBornOldRow
    split
    · rename_i hv
      exact checkerboardMixedSpectatorPair_sharp_born_lift c x hx H h v hv
        (checkerboardMixedSpectatorMarginal_sharp c x H D p v hv).choose (Q v)
    · rename_i hv
      exact checkerboardMixedSpectatorPair_ordinary_born_lift c x hx H h v hv
        (checkerboardMixedSpectatorMarginal_ordinary c x H D p v hv).choose (Q v)
  have hFamily : (fun v : ChildSpectator c x ↦ (checkerboardMixedSpectatorPair c x hx H h v (Q v)).2.val) =
      (fun v ↦ c.spectatorLift d x hx rfl v.val (mixedBornOldRow c x H v (Q v))) := funext hSite
  have hGroup : R₀.submatrix g.symm g.symm = R ⊗ₖ J := by
    unfold R₀
    rw [hFamily]
    exact checkerboardBornMovedChart_lift c x hx (fun v ↦ mixedBornOldRow c x H v (Q v))
  have hAction : (R ⊗ₖ J).submatrix w w = L :=
    checkerboardMixedWickIndex_movedAction c x hx H hD hp Q
  have he : (g.symm ∘ w) = e.symm := funext fun i ↦ g.symm_apply_apply (e.symm i)
  have hLift := congrArg (fun A ↦ A.submatrix w w) hGroup
  rw [Matrix.submatrix_submatrix, he, hAction] at hLift
  rw [hM, conjugation_submatrix e.symm R₀ B, hLift]

private theorem mixedWickIndex_partialTrace [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardMixedWickIndex c x hx H hD hp
    let B := d.groupedDensity (bornDefectRows A H h) U S
    partialTraceRight (partialTraceLeft (B.submatrix e.symm e.symm)) =
      checkerboardNumberedMixedBornMarginal c x hx A H U h hD hp := by
  intro d S e B
  unfold checkerboardNumberedMixedBornMarginal checkerboardJointSharpBornState
  ext a b
  simp only [partialTraceRight_apply, partialTraceLeft_apply, Matrix.submatrix_apply]
  rfl

set_option maxHeartbeats 1700000 in
/-- At every native mixed Haar draw and every Gaussian draw, the actual
signed Born readout is the adjoint-rotated numbered Wick coefficient. -/
theorem checkerboardMixedRotatedBorn_readRight_eq_coefficient [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v)
    (z : gaussianGraphSamples G D p)
    (U : {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U})
    (j : c.OtherSelectedEdge x → Direction D) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := (c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    let T := checkerboardChildMarginal c x hx (partialTraceRight ((M.2 U).submatrix e e))
    let es := checkerboardMixedHaarList c x H hD hp
    let B := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp
    readRight T (indexedObservable j) =
      checkerboardSpectatorCoefficient es B
        (checkerboardBoundarySampleInv es (checkerboardMixedHaarNumbering c x H hD hp Q))
        (checkerboardMixedWickDirection c x hx H hD hp j) := by
  classical
  intro S e M T es B
  apply Matrix.eq_of_forall_trace_mul_eq
  intro F
  have hPair := checkerboardGroupedChild_readRight_trace_pairing c x hx j F (M.2 U)
  change (readRight T (indexedObservable j) * F).trace = _ at hPair
  rw [hPair, checkerboardSpectatorCoefficient_trace_pairing]
  let w := checkerboardMixedWickIndex c x hx H hD hp
  rw [← Matrix.trace_submatrix_equiv w.symm,
    ← Matrix.submatrix_mul_equiv _ _ w.symm w.symm w.symm,
    checkerboardMixedWickIndex_rotatedBorn c x hx H h hD hp Q z U,
    checkerboardMixedWickIndex_probe c x hx H hD hp j F]
  let A := ((c.fullDeletion x).groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U.val S).submatrix
    w.symm w.symm
  have hB : partialTraceRight (partialTraceLeft A) = B :=
    mixedWickIndex_partialTrace c x hx (gaussianGraphRows z) H U.val h hD hp
  have hTrace := @checkerboardWickBoundaryRotation_trace D (CheckerboardSharpSlots c x H p)
    (FreshLabels c x D) (ExteriorOld c x D) inferInstance inferInstance inferInstance
    (Classical.decEq _) (Classical.decEq _) (Classical.decEq _) es
    (checkerboardMixedHaarNumbering c x H hD hp Q) (checkerboardMixedWickDirection c x hx H hD hp j) F A
  dsimp only at hTrace
  rw [hB] at hTrace
  exact hTrace

end PEPSProofs.ReadoutBorn

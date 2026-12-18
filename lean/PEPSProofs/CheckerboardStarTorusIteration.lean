import PEPSProofs.CheckerboardStarTorusProfiles

/-! Iterate the exact coordinate transport along a finite branch of the
star witness, including the two-neighborhood trim at each expanded state. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- A planar branch retains exactly the specified child inputs and
optionally keeps the old spectators. -/
inductive StarPlanarTrace (R₀ : Finset (ℤ × ℤ)) (E₀ : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    ℕ → Finset (ℤ × ℤ) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Prop where
  | initial : StarPlanarTrace R₀ E₀ 0 R₀ E₀
  | deletion {n R E} (prior : StarPlanarTrace R₀ E₀ n R E) (x : ℤ × ℤ)
      (hx : x ∈ E.image Prod.fst) (K : Finset (ℤ × ℤ))
      (hK : K ⊆ starPlanarFresh (starPlanarTrim R E) x) (keep : Bool) :
      StarPlanarTrace R₀ E₀ (n+1) (insert x (starPlanarTrim R E)) (starPlanarChildEdges E x K keep)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- A finite actual branch of the bounded star witness. The deletion root
is one of the selected surviving endpoints at every expansion. -/
inductive StarTorusTrace (initialCut : Cut (torusGraph L L)) :
    ℕ → Cut (torusGraph L L) → Prop where
  | initial : StarTorusTrace initialCut 0 initialCut
  | deletion {n c} (prior : StarTorusTrace initialCut n c) (x : TorusVertex L L)
      (hx : x ∈ c.selected.image Prod.fst) (J : Finset (TorusVertex L L))
      (hJ : J ⊆ c.trimForStar.freshNeighbors x) (keep : Bool) :
      StarTorusTrace initialCut (n+1) (c.trimForStar.eraseRoot x J hJ keep)

private theorem starPlanarTrim_subset (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    starPlanarTrim R E ⊆ R := by
  classical
  exact Finset.filter_subset _ _

/-- A bounded actual star continuation lifts step by step to the planar
trim and erase rules. After (n) deletions the offsets remain in the
initial box with radius increased by (n). -/
theorem starTorus_trace_lift {r n : ℕ} (root : TorusVertex L L) (turns : Fin 4)
    (start finish : Cut (torusGraph L L))
    (R₀ : Finset (ℤ × ℤ)) (E₀ : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : start.removed = R₀.image (starTorusChart root turns))
    (hSelected : start.selected = E₀.image (starTorusEdgeChart root turns))
    (hR₀ : ∀ p ∈ R₀, inOffsetBox r p) (hE₀ : ∀ e ∈ E₀, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (trace : StarTorusTrace start n finish) (hL : 2*(r+n)+3 ≤ L) :
    ∃ R E, StarPlanarTrace R₀ E₀ n R E ∧
      finish.removed = R.image (starTorusChart root turns) ∧
      finish.selected = E.image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ R, inOffsetBox (r+n) p) ∧ ∀ e ∈ E, inOffsetBox (r+n) e.1 ∧ inOffsetBox (r+n) e.2 := by
  induction trace with
  | initial => exact ⟨R₀,E₀,.initial,hRemoved,hSelected,hR₀,hE₀⟩
  | @deletion n c prefixTrace v hv J hJ keep ih =>
    obtain ⟨R,E,hTrace,hRtorus,hEtorus,hRbox,hEbox⟩ := ih (by omega)
    obtain ⟨e,he,hvEq⟩ := Finset.mem_image.mp hv
    rw [hEtorus] at he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    change starTorusChart root turns p.1 = v at hvEq
    subst v
    have hTrim := starTorus_trim_transport (r := r+n) (by omega) root turns c R E hRtorus hEtorus
      hRbox (fun e he ↦ (hEbox e he).1)
    have hTrimBox (y : ℤ × ℤ) (hy : y ∈ starPlanarTrim R E) : inOffsetBox (r+n) y :=
      hRbox y (starPlanarTrim_subset R E hy)
    obtain ⟨K,hK,hImage,hCard,hChildR,hChildE,hChildRBox,hChildEBox⟩ :=
      starTorus_child_transport (r := r+n) (by omega) root turns p.1 (hEbox p hp).1
        c.trimForStar (starPlanarTrim R E) E hTrim.1 hTrim.2 hTrimBox hEbox J hJ keep
    exact ⟨_,_,.deletion hTrace p.1 (Finset.mem_image_of_mem _ hp) K hK keep,
      hChildR,hChildE,hChildRBox,hChildEBox⟩

/-- The ten-deletion horizon of the certificate fits in the radius-eleven
coordinate chart of an actual initial torus star. -/
theorem starTorus_depth10_lift (hL : 25 ≤ L) (root : TorusVertex L L)
    (start finish : Cut (torusGraph L L)) (hCenter : start.removed = {root})
    (hNonempty : start.selected.Nonempty) (hArity : start.selected.card ≤ 3)
    {n : ℕ} (hn : n ≤ 10) (trace : StarTorusTrace start n finish) :
    ∃ (shape turns : Fin 4) (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))),
      StarPlanarTrace {0} (starRepresentativeEdges shape) n R E ∧
      finish.removed = R.image (starTorusChart root turns) ∧
      finish.selected = E.image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ R, inOffsetBox (1+n) p) ∧ ∀ e ∈ E, inOffsetBox (1+n) e.1 ∧ inOffsetBox (1+n) e.2 := by
  obtain ⟨shape,turns,hR,hE,hSize⟩ := starTorus_cut_classify (by omega) start root hCenter hNonempty hArity
  have hw (e : (ℤ × ℤ) × (ℤ × ℤ)) (he : e ∈ starRepresentativeEdges shape) :
      inOffsetBox 1 e.1 ∧ inOffsetBox 1 e.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨starSpoke_inOffsetBox i, by simp [inOffsetBox]⟩
  have hR' : start.removed = ({0} : Finset (ℤ × ℤ)).image (starTorusChart root turns) := by
    rwa [Finset.image_singleton]
  obtain ⟨R,E,hPlanar,hRm,hSel,hRBox,hEBox⟩ := starTorus_trace_lift (r := 1) root turns
    start finish {0} (starRepresentativeEdges shape) hR' hE (by simp [inOffsetBox]) hw trace (by omega)
  exact ⟨shape,turns,R,E,hPlanar,hRm,hSel,hRBox,hEBox⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar

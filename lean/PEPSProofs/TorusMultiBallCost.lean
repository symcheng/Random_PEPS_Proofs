import PEPSProofs.ProjectorReadout
import PEPSProofs.TorusMultiBall
import PEPSProofs.TorusPrefixCost

/-! Exact counted contractions on the compressed guarded rectangle, with
precomputed physical rows for a fixed product projection. -/

namespace PEPSProofs.TorusArithmetic

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusBondNetwork torusIncidentLegEquiv
  torusIncidentLeg torusIncidentFamily graphBondNetwork graphBondNetwork_torusIncidentFamily torusEdgeEquiv)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_vectorOfFnM run_bind run_pure)
open scoped Matrix ComplexConjugate BigOperators
open FrontierFive (Cut)

abbrev DoubleLeg (D : ℕ) := Fin D × Fin D
abbrev DoubleSite (D : ℕ) := DoubleLeg D × DoubleLeg D × DoubleLeg D × DoubleLeg D

section Rectangular

variable {W H D p : ℕ} [NeZero W] [NeZero H]
variable [Fact (1 < W)] [Fact (1 < H)] [Fact (2 < W)] [Fact (2 < H)]

private theorem rectangular_edge_card : Fintype.card (Edge (torusGraph W H)) = 2 * (W * H) := by
  have h := Fintype.card_congr (torusEdgeEquiv (width := W) (height := H))
  simpa [TorusVertex, two_mul] using h.symm

noncomputable def pairedRectSite (M : SiteOperators (torusGraph W H) D)
    (v : TorusVertex W H) (q : Fin 4 → DoubleLeg D) : ℂ :=
  M v (fun e => (q ((torusIncidentLegEquiv v).symm e)).1)
    (fun e => (q ((torusIncidentLegEquiv v).symm e)).2)

noncomputable def pairedRectOperator (M : SiteOperators (torusGraph W H) D)
    (v : TorusVertex W H) (q : DoubleSite D) : ℂ :=
  pairedRectSite M v ![q.1, q.2.1, q.2.2.1, q.2.2.2]

theorem doubleContraction_eq_rectangularBondNetwork (M : SiteOperators (torusGraph W H) D) :
    doubleContraction M = torusBondNetwork (pairedRectOperator M) 1 1 := by
  let site : (v : TorusVertex W H) → (Fin 4 → DoubleLeg D) → Unit → ℂ :=
    fun v q _ => pairedRectSite M v q
  let σ : TorusVertex W H → Unit := fun _ => ()
  have h : graphBondNetwork (torusIncidentFamily site) σ =
      torusBondNetwork (pairedRectOperator M) 1 1 := graphBondNetwork_torusIncidentFamily site σ
  let E := Edge (torusGraph W H)
  let e : ((E → Fin D) × (E → Fin D)) ≃ (E → DoubleLeg D) :=
    (Equiv.arrowProdEquivProdArrow E (fun _ => Fin D) (fun _ => Fin D)).symm
  rw [← h, doubleContraction, ← Fintype.sum_prod_type', graphBondNetwork, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun v _ => ?_
  have hleg (i) : (torusIncidentLeg v) ((torusIncidentLegEquiv v).symm i) = i :=
    (torusIncidentLegEquiv v).apply_symm_apply i
  simp only [torusIncidentFamily, site, pairedRectSite, hleg]
  rfl

private noncomputable def rectPairedGramEntry (A : SiteRows (torusGraph W H) D p)
    (U : Finset (TorusVertex W H)) (v : TorusVertex W H) (q : DoubleSite D) : Arithmetic ℂ := do
  let legs : Fin 4 → DoubleLeg D := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  let e := (torusIncidentLegEquiv v).symm
  let ket := fun w => (legs (e w)).1
  let bra := fun w => (legs (e w)).2
  let value ← gramEntry p (fun s => A v s ket) (fun s => A v s bra)
  pure (if v ∈ U then value else if ket = bra then 1 else 0)

private theorem run_rectPairedGramEntry (A : SiteRows (torusGraph W H) D p)
    (U : Finset (TorusVertex W H)) (v : TorusVertex W H) (q : DoubleSite D) :
    (rectPairedGramEntry A U v q).run =
      (pairedRectOperator (activityOperators A U) v q, Multiplicative.ofAdd (3 * p + 2)) := by
  simp only [rectPairedGramEntry, run_bind, run_gramEntry, run_pure, pairedRectOperator, pairedRectSite]
  congr 1
  by_cases hv : v ∈ U <;> simp [activityOperators, activeGram, hv, Matrix.one_apply]

/-- Materialize the site operators, use the native periodic row contraction,
and divide out the virtual labels. -/
noncomputable def rectangularActivityContraction (A : SiteRows (torusGraph W H) D p)
    (U : Finset (TorusVertex W H)) : Arithmetic ℝ := do
  let entries ← materialize (fun q : TorusVertex W H × DoubleSite D => rectPairedGramEntry A U q.1 q.2)
  let z ← periodicContraction (fun v q => entries (v, q))
  let scale ← realPower (D : ℝ) (Fintype.card (Edge (torusGraph W H)))
  WriterT.mk (z.re / scale, Multiplicative.ofAdd 1)

end Rectangular

def rectangularActivityCount (W H D p : ℕ) : ℕ :=
  let n := (D * D) ^ W
  (W * H) * D ^ 8 * (3 * p + 2) + H * (W + 3) * n ^ 3 + n + 2 * (W * H) + 1

theorem run_rectangularActivityContraction {W H D p : ℕ} [NeZero W] [NeZero H]
    [Fact (1 < W)] [Fact (1 < H)] [Fact (2 < W)] [Fact (2 < H)]
    (A : SiteRows (torusGraph W H) D p) (U : Finset (TorusVertex W H)) :
    (rectangularActivityContraction A U).run =
      (partialContraction A U, Multiplicative.ofAdd (rectangularActivityCount W H D p)) := by
  let values := fun q : TorusVertex W H × DoubleSite D =>
    pairedRectOperator (activityOperators A U) q.1 q.2
  have h := run_materialize (fun q : TorusVertex W H × DoubleSite D => rectPairedGramEntry A U q.1 q.2)
    values (fun q => run_rectPairedGramEntry A U q.1 q.2)
  simp only [rectangularActivityContraction, run_bind, h, run_periodicContraction,
    WriterT.run_mk, ← doubleContraction_eq_rectangularBondNetwork, run_realPower,
    partialContraction, values]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, TorusSlice,
    TorusVertex, DoubleSite, DoubleLeg, rectangular_edge_card, rectangularActivityCount]
  let n := (D * D) ^ W
  change W * H * (D * D * (D * D * (D * D * (D * D)))) * (3 * p + 2) +
      (H * (W + 3) * n ^ 3 + n + (2 * (W * H) + 1)) =
    W * H * D ^ 8 * (3 * p + 2) + H * (W + 3) * n ^ 3 + n + 2 * (W * H) + 1
  ring

theorem rectangularActivityCount_le_square {W H M D p : ℕ} (hW : W ≤ M) (hH : H ≤ M)
    (hD : 2 ≤ D) : rectangularActivityCount W H D p ≤ torusActivityCount M D p := by
  have hDp : 0 < D := by omega
  have hBond : (D * D) ^ W ≤ (D * D) ^ M := Nat.pow_le_pow_right (Nat.mul_pos hDp hDp) hW
  dsimp only [rectangularActivityCount, torusActivityCount]
  gcongr

section Square

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem squareSiteIndex_card (v : TorusVertex L L) :
    Fintype.card (SiteIndex (torusGraph L L) D v) = D ^ 4 := by
  let e : SiteIndex (torusGraph L L) D v ≃ (Fin 4 → Fin D) :=
    (torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl (Fin D))
  simpa using Fintype.card_congr e

private noncomputable def collapsedPhysicalEntry (φ row : Fin p → ℂ) : Arithmetic ℂ := do
  let conjugates ← Vector.ofFnM fun s => scalarOp (fun z _ => star z) (φ s) 0
  dot (fun s => conjugates[s.val]) row

private theorem run_collapsedPhysicalEntry (φ row : Fin p → ℂ) :
    (collapsedPhysicalEntry φ row).run =
      (∑ s, star (φ s) * row s, Multiplicative.ofAdd (3 * p)) := by
  have h := run_vectorOfFnM (fun s : Fin p => scalarOp (fun z _ => star z) (φ s) 0)
    (fun s => star (φ s)) (c := 1) (fun _ => rfl)
  simp only [collapsedPhysicalEntry, run_bind, h, Vector.getElem_ofFn, run_dot]
  congr 1
  change p * 1 + 2 * p = 3 * p
  omega

variable [NeZero p]

/-- Evaluate each collapsed physical row once on the measured sites, then
serve the padded rows as entries of the projected input. -/
noncomputable def torusProjectRowsArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) :
    Arithmetic (SquareTorusRows L D p) := do
  let entries ← materialize (fun q : (v : c.removed) × SiteIndex (torusGraph L L) D v.1 =>
    collapsedPhysicalEntry (φ q.1) (fun s => A q.1.1 s q.2))
  pure fun v => if hv : v ∈ c.removed then fun s i =>
    if s = 0 then entries ⟨⟨v, hv⟩, i⟩ else 0
  else A v

theorem run_torusProjectRowsArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) :
    (torusProjectRowsArithmetic c A φ).run =
      (c.projectedSiteRows A φ, Multiplicative.ofAdd (c.removed.card * D ^ 4 * (3 * p))) := by
  let v : ((x : c.removed) × SiteIndex (torusGraph L L) D x.1) → ℂ :=
    fun q => ∑ s, star (φ q.1 s) * A q.1.1 s q.2
  have h := run_materialize _ v (fun q => run_collapsedPhysicalEntry (φ q.1) (fun s => A q.1.1 s q.2))
  rw [torusProjectRowsArithmetic, run_bind, h, run_pure]
  refine Prod.ext rfl ?_
  simp only [Fintype.card_sigma, squareSiteIndex_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  rfl

/-- Transport the active data to the guarded rectangle before doing any scalar
arithmetic on the local contraction. -/
noncomputable def multiBallActivityContraction (C : Finset (TorusVertex L L)) (hC : C.Nonempty)
    (r : ℕ) (A : SquareTorusRows L D p) (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall C r) :
    Arithmetic ℝ := by
  have hs := torusMultiFootprint_sizes C hC (Fact.out : 2 < L) r
  let _ : NeZero (torusMultiWidth C r) := ⟨by omega⟩
  let _ : NeZero (torusMultiHeight C r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiWidth C r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiHeight C r) := ⟨by omega⟩
  let _ : Fact (2 < torusMultiWidth C r) := ⟨hs.1⟩
  let _ : Fact (2 < torusMultiHeight C r) := ⟨hs.2.1⟩
  exact rectangularActivityContraction ((torusMultiSupportIso C r U hU).transportRows A)
    (torusMultiSupport C r U hU)

def multiBallActivityCount (C : Finset (TorusVertex L L)) (r D p : ℕ) : ℕ :=
  rectangularActivityCount (torusMultiWidth C r) (torusMultiHeight C r) D p

omit [NeZero p] in
theorem run_multiBallActivityContraction (C : Finset (TorusVertex L L)) (hC : C.Nonempty)
    (r : ℕ) (A : SquareTorusRows L D p) (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall C r)
    (hD : D ≠ 0) :
    (multiBallActivityContraction C hC r A U hU).run =
      (partialContraction A U, Multiplicative.ofAdd (multiBallActivityCount C r D p)) := by
  have hs := torusMultiFootprint_sizes C hC (Fact.out : 2 < L) r
  let _ : NeZero (torusMultiWidth C r) := ⟨by omega⟩
  let _ : NeZero (torusMultiHeight C r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiWidth C r) := ⟨by omega⟩
  let _ : Fact (1 < torusMultiHeight C r) := ⟨by omega⟩
  let _ : Fact (2 < torusMultiWidth C r) := ⟨hs.1⟩
  let _ : Fact (2 < torusMultiHeight C r) := ⟨hs.2.1⟩
  rw [multiBallActivityContraction, run_rectangularActivityContraction,
    ← partialContraction_eq_multiBall_torus C r hD A U hU]
  rfl

omit [NeZero p] [Fact (2 < L)] in
private theorem fixedCluster_active_subset (c : Cut (torusGraph L L)) (r : ℕ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) :
    U ∪ c.removed ⊆ torusMultiBall c.removed r := by
  apply Finset.union_subset hU
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [torusPrefixBall]⟩

/-- The numerator contracts the active exterior and the projected cluster
using the compressed rectangle. -/
noncomputable def fixedClusterNumeratorArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) : Arithmetic ℝ := do
  let B ← torusProjectRowsArithmetic c A φ
  multiBallActivityContraction c.removed hC r B (U ∪ c.removed) (fixedCluster_active_subset c r U hU)

theorem run_fixedClusterNumeratorArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) (hD : D ≠ 0) :
    (fixedClusterNumeratorArithmetic c hC r A φ U hU).run =
      (partialContraction (c.projectedSiteRows A φ) (U ∪ c.removed),
        Multiplicative.ofAdd (c.removed.card * D ^ 4 * (3 * p) +
          multiBallActivityCount c.removed r D p)) := by
  rw [fixedClusterNumeratorArithmetic, run_bind, run_torusProjectRowsArithmetic,
    run_multiBallActivityContraction _ _ _ _ _ _ hD]
  rfl

/-- The denominator fills the same active region with ordinary site rows. -/
noncomputable def fixedClusterDenominatorArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) : Arithmetic ℝ :=
  multiBallActivityContraction c.removed hC r A (U ∪ c.removed) (fixedCluster_active_subset c r U hU)

omit [NeZero p] in
theorem run_fixedClusterDenominatorArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) (hD : D ≠ 0) :
    (fixedClusterDenominatorArithmetic c hC r A U hU).run =
      (partialContraction A (U ∪ c.removed), Multiplicative.ofAdd (multiBallActivityCount c.removed r D p)) :=
  run_multiBallActivityContraction _ _ _ _ _ _ hD

/-- Compute a fixed product-projector probability with a truncated exterior. -/
noncomputable def fixedClusterBornArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) : Arithmetic ℝ :=
  countedRatio (fixedClusterNumeratorArithmetic c hC r A φ U hU)
    (fixedClusterDenominatorArithmetic c hC r A U hU)

def fixedClusterBornCount (C : Finset (TorusVertex L L)) (r D p : ℕ) : ℕ :=
  C.card * D ^ 4 * (3 * p) + 2 * multiBallActivityCount C r D p + 1

theorem run_fixedClusterBornArithmetic (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) (hD : D ≠ 0) :
    (fixedClusterBornArithmetic c hC r A φ U hU).run =
      (partialContraction (c.projectedSiteRows A φ) (U ∪ c.removed) /
        partialContraction A (U ∪ c.removed), Multiplicative.ofAdd (fixedClusterBornCount c.removed r D p)) := by
  rw [fixedClusterBornArithmetic, run_countedRatio _ _ _ _ _ _
    (run_fixedClusterNumeratorArithmetic c hC r A φ U hU hD)
    (run_fixedClusterDenominatorArithmetic c hC r A U hU hD)]
  simp only [fixedClusterBornCount, two_mul, Nat.add_assoc]

/-- The computed ratio is the projected readout divided by the ordinary
readout on the same trace-normalized exterior state. -/
theorem fixedClusterBornArithmetic_eq_readout (c : Cut (torusGraph L L))
    (hC : c.removed.Nonempty) (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r)
    (hDis : Disjoint U c.removed) (hD : D ≠ 0)
    (hT : (c.cutGram A U).trace ≠ 0) (hF : partialContraction A U ≠ 0) :
    (fixedClusterBornArithmetic c hC r A φ U hU).run.1 =
      c.normalizedCutReadout A U (fun v => activeGram (c.projectedSiteRows A φ) v.1) /
        c.normalizedCutReadout A U (fun v => activeGram A v.1) := by
  let B := c.projectedSiteRows A φ
  have hOutside (v : c.Remaining) : B v.1 = A v.1 := c.projectedSiteRows_remaining A φ v
  have hAct : activityOperators B U = activityOperators A U := by
    funext v
    by_cases hv : v ∈ U
    · have hnv : v ∉ c.removed := fun h => Finset.disjoint_left.mp hDis hv h
      simp [activityOperators, activeGram, hv, hOutside ⟨v, hnv⟩]
    · simp [activityOperators, hv]
  have hBase : partialContraction B U = partialContraction A U := by
    simp only [partialContraction, hAct]
  have hSite (A' : SquareTorusRows L D p) :
      (fun v : c.removed => activityOperators A' c.removed v.1) =
        fun v : c.removed => activeGram A' v.1 := by
    funext v
    simp only [activityOperators, ite_eq_left v.2]
  have hNum := c.normalizedCutReadout_partialFill A B U c.removed hDis (Finset.Subset.refl _)
    hOutside hD hT
  have hDen := c.normalizedCutReadout_partialFill A A U c.removed hDis (Finset.Subset.refl _)
    (fun _ => rfl) hD hT
  rw [hSite B, hBase] at hNum
  rw [hSite A] at hDen
  have hd : (D : ℝ) ^ Fintype.card c.InsideEdge ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD)
  rw [run_fixedClusterBornArithmetic c hC r A φ U hU hD]
  symm
  rw [← div_div_div_cancel_right₀ hd, hNum, hDen, div_div_div_cancel_right₀ hF]

omit [NeZero p] [Fact (1 < L)] [Fact (2 < L)] in
theorem fixedClusterBornCount_le (C : Finset (TorusVertex L L)) (hC : C.Nonempty)
    (hL : 3 ≤ L) (r : ℕ) (hD : 2 ≤ D) :
    fixedClusterBornCount C r D p ≤ (3 * p * C.card + 6 * p + 21) *
      D ^ (8 * (C.card * (2 * r + 3)) + 8) := by
  let M := C.card * (2 * r + 3)
  let e := D ^ (8 * M + 8)
  have hM : 0 < M := Nat.mul_pos (Finset.card_pos.mpr hC) (by omega)
  have hDp : 0 < D := by omega
  have hs := torusMultiFootprint_sizes C hC hL r
  have hc : multiBallActivityCount C r D p ≤ (3 * p + 10) * e :=
    (rectangularActivityCount_le_square hs.2.2.1 hs.2.2.2 hD).trans (torusActivityCount_le hM hD)
  have h4 : D ^ 4 ≤ e := Nat.pow_le_pow_right hDp (by omega)
  have h1 : 1 ≤ e := Nat.one_le_pow _ _ hDp
  calc
    fixedClusterBornCount C r D p ≤ C.card * e * (3 * p) + 2 * ((3 * p + 10) * e) + e := by
      unfold fixedClusterBornCount
      gcongr
    _ = _ := by dsimp only [e, M]; ring

omit [NeZero p] [Fact (1 < L)] [Fact (2 < L)] in
theorem fixedClusterBornCount_le_of_card_le (C : Finset (TorusVertex L L)) (hC : C.Nonempty)
    (hL : 3 ≤ L) (r : ℕ) (hD : 2 ≤ D) {m : ℕ} (hm : C.card ≤ m) :
    fixedClusterBornCount C r D p ≤ (3 * p * m + 6 * p + 21) *
      D ^ (8 * (m * (2 * r + 3)) + 8) := by
  refine (fixedClusterBornCount_le C hC hL r hD).trans ?_
  gcongr

omit [Fact (2 < L)] in
/-- The empty fixed set uses the constant estimator one. -/
theorem run_fixedClusterBorn_empty (c : Cut (torusGraph L L)) (hC : c.removed = ∅)
    (r : ℕ) (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusMultiBall c.removed r) (hD : D ≠ 0) :
    (pure (1 : ℝ) : Arithmetic ℝ).run =
      (partialContraction (c.projectedSiteRows A φ) (U ∪ c.removed) /
        partialContraction A (U ∪ c.removed), Multiplicative.ofAdd 0) := by
  have hE : U = ∅ := by
    apply Finset.subset_empty.mp
    simpa [torusMultiBall, hC] using hU
  simp only [run_pure, hE, hC, Finset.empty_union, partialContraction_empty _ hD, div_self one_ne_zero]

end Square

end PEPSProofs.TorusArithmetic

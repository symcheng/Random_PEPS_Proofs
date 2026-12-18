import PEPSProofs.ReadoutModel
import PEPSProofs.TorusGuardBox
import PEPSProofs.TorusPrefixCost

/-! Count diagonal physical weights and sweep the doubled network on a
guarded torus containing the ball. The square roots in the analytic
transport proof are absent from the arithmetic program. -/

open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure run_vectorOfFnM)
open scoped BigOperators ComplexConjugate Matrix

namespace PEPSProofs.ReadoutBorn

open TorusArithmetic (dot run_dot materialize run_materialize periodicContraction run_periodicContraction
  realPower run_realPower torusActivityCount)

private abbrev Bond (D : ℕ) := Fin D × Fin D
private abbrev Quad (D : ℕ) := Bond D × Bond D × Bond D × Bond D

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private noncomputable def weightedDot (w : Fin 2 → ℝ) (a b : Fin 2 → ℂ) : Arithmetic ℂ := do
  let left ← Vector.ofFnM (fun s : Fin 2 ↦ WriterT.mk ((w s : ℂ) * a s, Multiplicative.ofAdd 1))
  let right ← Vector.ofFnM (fun s : Fin 2 ↦ WriterT.mk (conj (b s), Multiplicative.ofAdd 1))
  dot (fun s : Fin 2 ↦ left[s.val]) (fun s : Fin 2 ↦ right[s.val])

private theorem run_weightedDot (w : Fin 2 → ℝ) (a b : Fin 2 → ℂ) :
    (weightedDot w a b).run =
      (∑ s, (w s : ℂ) * (a s * conj (b s)), Multiplicative.ofAdd 8) := by
  have ha := run_vectorOfFnM
    (fun s : Fin 2 ↦ WriterT.mk ((w s : ℂ) * a s, Multiplicative.ofAdd 1))
    (fun s ↦ (w s : ℂ) * a s) (fun _ ↦ rfl)
  have hb := run_vectorOfFnM
    (fun s : Fin 2 ↦ WriterT.mk (conj (b s), Multiplicative.ofAdd 1))
    (fun s ↦ conj (b s)) (fun _ ↦ rfl)
  simp only [weightedDot, run_bind, ha, hb, Vector.getElem_ofFn, run_dot, mul_assoc]
  rfl

private noncomputable def weightedEntry (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (U : Finset (TorusVertex L L))
    (v : TorusVertex L L) (q : Quad D) : Arithmetic ℂ := do
  let legs : Fin 4 → Bond D := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  let e := (torusIncidentLegEquiv v).symm
  let ket := fun i ↦ (legs (e i)).1
  let bra := fun i ↦ (legs (e i)).2
  let g ← weightedDot (w v) (fun s ↦ A v s ket) (fun s ↦ A v s bra)
  pure (if v ∈ U then g else if ket = bra then 1 else 0)

private theorem run_weightedEntry (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (U : Finset (TorusVertex L L))
    (v : TorusVertex L L) (q : Quad D) :
    (weightedEntry A w U v q).run =
      (torusPairedOperator (weightedOperators A w U) v q, Multiplicative.ofAdd 8) := by
  simp only [weightedEntry, run_bind, run_weightedDot, run_pure, torusPairedOperator, torusPairedSite]
  congr 1
  by_cases hv : v ∈ U
  · simp only [hv, ite_true, weightedOperators, weightedGram, Matrix.of_apply]
  · simp [hv, weightedOperators, Matrix.one_apply]

/-- Count the weighted double layer without inserting square roots into
physical amplitudes. The usual transfer sweep supplies the remaining cost. -/
noncomputable def weightedTorusContraction (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (U : Finset (TorusVertex L L)) : Arithmetic ℝ := do
  let entries ← materialize (fun q : TorusVertex L L × Quad D ↦ weightedEntry A w U q.1 q.2)
  let z ← periodicContraction (fun v q ↦ entries (v, q))
  let scale ← realPower (D : ℝ) (Fintype.card (ManyBody.Edge (torusGraph L L)))
  WriterT.mk (z.re / scale, Multiplicative.ofAdd 1)

theorem run_weightedTorusContraction (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (U : Finset (TorusVertex L L)) :
    (weightedTorusContraction A w U).run = (contractWeights A w U, Multiplicative.ofAdd (torusActivityCount L D 2)) := by
  have ht := run_materialize (fun q : TorusVertex L L × Quad D ↦ weightedEntry A w U q.1 q.2)
    (fun q ↦ torusPairedOperator (weightedOperators A w U) q.1 q.2) (fun q ↦ run_weightedEntry A w U q.1 q.2)
  simp only [weightedTorusContraction, run_bind, ht, run_periodicContraction, run_realPower, WriterT.run_mk,
    ← doubleContraction_eq_torusBondNetwork, contractWeights, normalizedContraction]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, TorusSlice,
    TorusVertex, Quad, Bond, squareTorus_edge_card]
  let n := (D * D) ^ L
  change L * L * (D * D * (D * D * (D * D * (D * D)))) * 8 +
      (L * (L + 3) * n ^ 3 + n + (2 * (L * L) + 1)) =
    L * L * D ^ 8 * 8 + L * (L + 3) * n ^ 3 + n + 2 * (L * L) + 1
  ring

section Transport

variable {V W : Type*} [Fintype V] [Fintype W] [LinearOrder V] [LinearOrder W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {U : Finset V} {S : Finset W}

/-- On the transported support, read the weight at the corresponding
original site. Off the support the weight is unused. -/
noncomputable def transportWeights (iso : SupportIncidenceIso G U H S)
    (w : V → Fin 2 → ℝ) (v : W) (s : Fin 2) : ℝ :=
  if hv : v ∈ S then w (iso.site.symm ⟨v, hv⟩).1 s else 0

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem transportWeights_nonneg (iso : SupportIncidenceIso G U H S)
    (w : V → Fin 2 → ℝ) (hw : ∀ v a, 0 ≤ w v a) (v : W) (a : Fin 2) : 0 ≤ transportWeights iso w v a := by
  unfold transportWeights
  split
  · exact hw _ _
  · exact le_rfl

theorem contractWeights_transport (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D 2) (w : V → Fin 2 → ℝ) (hw : ∀ v a, 0 ≤ w v a) (hD : D ≠ 0) :
    contractWeights A w U = contractWeights (iso.transportRows A) (transportWeights iso w) S := by
  rw [contractWeights_eq_partialContraction _ _ hw,
    contractWeights_eq_partialContraction _ _ (transportWeights_nonneg iso w hw)]
  apply partialContraction_congr_support iso _ _ hD
  intro v s η
  simp only [weightedRows, transportWeights, dite_eq_left (iso.site v).property, iso.transportRows_apply]
  rw [show (⟨(iso.site v).1, (iso.site v).property⟩ : S) = iso.site v by rfl, Equiv.symm_apply_apply]

end Transport

private noncomputable def weightedGuardArithmetic (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) {R : ℕ} (hL : 2 * R + 3 ≤ L) (root : TorusVertex L L) : Arithmetic ℝ := by
  let _ : NeZero (2 * R + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * R + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * R + 3) := ⟨by omega⟩
  let U := torusPrefixBall root R
  let target : TorusVertex (2 * R + 3) (2 * R + 3) := (0, 0)
  let S := torusOffsetSupport target (torusSupportOffsets root R U)
  let iso := guardedTorusSupportIso hL root target U (Finset.Subset.rfl)
  exact weightedTorusContraction (iso.transportRows A) (transportWeights iso w) S

omit [Fact (2 < L)] in
private theorem run_weightedGuardArithmetic (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (hw : ∀ v a, 0 ≤ w v a) (hD : D ≠ 0)
    {R : ℕ} (hL : 2 * R + 3 ≤ L) (root : TorusVertex L L) :
    (weightedGuardArithmetic A w hL root).run =
      (contractWeights A w (torusPrefixBall root R), Multiplicative.ofAdd (torusActivityCount (2 * R + 3) D 2)) := by
  let _ : NeZero (2 * R + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * R + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * R + 3) := ⟨by omega⟩
  rw [weightedGuardArithmetic, run_weightedTorusContraction, ← contractWeights_transport _ A w hw hD]

/-- Use the guard torus when it fits, and otherwise sweep the original
torus with precisely the same retained ball. -/
noncomputable def weightedBallArithmetic (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (root : TorusVertex L L) (R : ℕ) : Arithmetic ℝ :=
  if hL : 2 * R + 3 ≤ L then weightedGuardArithmetic A w hL root
  else weightedTorusContraction A w (torusPrefixBall root R)

theorem run_weightedBallArithmetic (A : SquareTorusRows L D 2)
    (w : TorusVertex L L → Fin 2 → ℝ) (hw : ∀ v a, 0 ≤ w v a) (hD : D ≠ 0)
    (root : TorusVertex L L) (R : ℕ) :
    (weightedBallArithmetic A w root R).run =
      (contractWeights A w (torusPrefixBall root R), Multiplicative.ofAdd (torusActivityCount (min L (2 * R + 3)) D 2)) := by
  by_cases hL : 2 * R + 3 ≤ L
  · rw [weightedBallArithmetic, dite_eq_left hL, min_eq_right hL, run_weightedGuardArithmetic A w hw hD]
  · rw [weightedBallArithmetic, dite_eq_right hL, min_eq_left (Nat.le_of_not_ge hL), run_weightedTorusContraction]

end PEPSProofs.ReadoutBorn

import PEPSProofs.TorusArithmeticCost
import PEPSProofs.TorusContraction
import PEPSProofs.TorusPrefixEstimator

/-! The counted torus contraction includes the site Gram operators. -/

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_vectorOfFnM)
open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv)
open scoped ComplexConjugate Matrix

namespace PEPSProofs.TorusArithmetic

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Vertex (L : ℕ) := TorusVertex L L
private abbrev Bond (D : ℕ) := Fin D × Fin D
private abbrev Quad (D : ℕ) := Bond D × Bond D × Bond D × Bond D

noncomputable def materialize {I : Type} [Fintype I] (f : I → Arithmetic ℂ) :
    Arithmetic (I → ℂ) := do
  let e := Fintype.equivFin I
  let entries ← Vector.ofFnM (fun i ↦ f (e.symm i))
  pure (fun i ↦ entries[(e i).val])

theorem run_materialize {I : Type} [Fintype I] (f : I → Arithmetic ℂ)
    (v : I → ℂ) {k : ℕ} (h : ∀ i, (f i).run = (v i, Multiplicative.ofAdd k)) :
    (materialize f).run = (v, Multiplicative.ofAdd (Fintype.card I * k)) := by
  let e := Fintype.equivFin I
  have hv := run_vectorOfFnM (fun i ↦ f (e.symm i)) (fun i ↦ v (e.symm i)) (fun i ↦ h _)
  change (Vector.ofFnM (fun i ↦ f (e.symm i)) >>= fun entries ↦
    pure (fun i ↦ entries[(e i).val])).run = _
  rw [TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, hv,
    TNLean.MPS.AreaLaw.RationalContractionCost.run_pure]
  simp [Vector.getElem_ofFn]

/-- The Gram computation counts a conjugation as one scalar operation. -/
noncomputable def gramEntry (p : ℕ) (a b : Fin p → ℂ) : Arithmetic ℂ := do
  let entries ← Vector.ofFnM (fun s ↦ WriterT.mk (conj (b s), Multiplicative.ofAdd 1))
  let z ← dot a (fun s ↦ entries[s.val])
  let invP ← WriterT.mk ((p : ℂ)⁻¹, Multiplicative.ofAdd 1)
  scalarOp (· * ·) invP z

theorem run_gramEntry (p : ℕ) (a b : Fin p → ℂ) :
    (gramEntry p a b).run =
      ((p : ℂ)⁻¹ * ∑ s, a s * conj (b s), Multiplicative.ofAdd (3 * p + 2)) := by
  have h := run_vectorOfFnM (fun s : Fin p ↦ WriterT.mk (conj (b s), Multiplicative.ofAdd 1))
    (fun s ↦ conj (b s)) (fun _ ↦ rfl)
  simp only [gramEntry, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    h, Vector.getElem_ofFn, run_dot, scalarOp, WriterT.run_mk]
  congr 1
  change p * 1 + (2 * p + (1 + 1)) = 3 * p + 2
  omega

private noncomputable def pairedGramEntry (A : SquareTorusRows L D p) (U : Finset (Vertex L))
    (v : Vertex L) (q : Quad D) : Arithmetic ℂ := do
  let q' : Fin 4 → Bond D := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  let e := (torusIncidentLegEquiv v).symm
  let i := fun w ↦ (q' (e w)).1
  let j := fun w ↦ (q' (e w)).2
  let value ← gramEntry p (fun s ↦ A v s i) (fun s ↦ A v s j)
  pure (if v ∈ U then value else if i = j then 1 else 0)

private theorem run_pairedGramEntry (A : SquareTorusRows L D p) (U : Finset (Vertex L))
    (v : Vertex L) (q : Quad D) :
    (pairedGramEntry A U v q).run =
      (torusPairedOperator (activityOperators A U) v q, Multiplicative.ofAdd (3 * p + 2)) := by
  simp only [pairedGramEntry, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, run_gramEntry,
    TNLean.MPS.AreaLaw.RationalContractionCost.run_pure, torusPairedOperator, torusPairedSite]
  congr 1
  by_cases hv : v ∈ U <;> simp [activityOperators, activeGram, hv, Matrix.one_apply]

/-- Construct the doubled site tensors once, for either a full torus sweep or
a separator-based strip sweep. -/
noncomputable def materializeActivityOperators (A : SquareTorusRows L D p)
    (U : Finset (Vertex L)) : Arithmetic ((Vertex L × Quad D) → ℂ) :=
  materialize (fun q : Vertex L × Quad D ↦ pairedGramEntry A U q.1 q.2)

theorem run_materializeActivityOperators (A : SquareTorusRows L D p) (U : Finset (Vertex L)) :
    (materializeActivityOperators A U).run =
      (fun q ↦ torusPairedOperator (activityOperators A U) q.1 q.2,
        Multiplicative.ofAdd ((L * L) * D ^ 8 * (3 * p + 2))) := by
  have h := run_materialize (fun q : Vertex L × Quad D ↦ pairedGramEntry A U q.1 q.2)
    (fun q ↦ torusPairedOperator (activityOperators A U) q.1 q.2)
    (fun q ↦ run_pairedGramEntry A U q.1 q.2)
  unfold materializeActivityOperators
  rw [h]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, TorusVertex, Vertex, Quad, Bond]
  change L * L * (D * D * (D * D * (D * D * (D * D)))) * (3 * p + 2) =
    L * L * D ^ 8 * (3 * p + 2)
  ring

/-- Evaluate a real power with a linear count. The bound absorbs this cost. -/
noncomputable def realPower (x : ℝ) : ℕ → Arithmetic ℝ
  | 0 => pure 1
  | n + 1 => do
    let y ← realPower x n
    WriterT.mk (y * x, Multiplicative.ofAdd 1)

@[simp] theorem run_realPower (x : ℝ) (n : ℕ) :
    (realPower x n).run = (x ^ n, Multiplicative.ofAdd n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [realPower, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      ih, WriterT.run_mk, pow_succ]
    rfl

/-- Count the arithmetic to build both layers at the sites and contract them
through the row transfer matrices. The final real division normalizes the bonds. -/
noncomputable def torusActivityContraction (A : SquareTorusRows L D p)
    (U : Finset (Vertex L)) : Arithmetic ℝ := do
  let entries ← materializeActivityOperators A U
  let z ← periodicContraction (fun v q ↦ entries (v, q))
  let scale ← realPower (D : ℝ) (Fintype.card (ManyBody.Edge (torusGraph L L)))
  WriterT.mk (z.re / scale, Multiplicative.ofAdd 1)

def torusActivityCount (L D p : ℕ) : ℕ :=
  let n := (D * D) ^ L
  (L * L) * D ^ 8 * (3 * p + 2) + L * (L + 3) * n ^ 3 + n + 2 * (L * L) + 1

theorem run_torusActivityContraction (A : SquareTorusRows L D p) (U : Finset (Vertex L)) :
    (torusActivityContraction A U).run =
      (partialContraction A U, Multiplicative.ofAdd (torusActivityCount L D p)) := by
  simp only [torusActivityContraction, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    run_materializeActivityOperators,
    run_periodicContraction, WriterT.run_mk, ← doubleContraction_eq_torusBondNetwork,
    run_realPower, partialContraction]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, TorusSlice,
    TorusVertex, Bond, squareTorus_edge_card]
  let n := (D * D) ^ L
  change (L * L * D ^ 8 * (3 * p + 2) +
      (L * (L + 3) * n ^ 3 + n + (2 * (L * L) + 1))) =
    L * L * D ^ 8 * (3 * p + 2) + L * (L + 3) * n ^ 3 + n + 2 * (L * L) + 1
  ring

theorem torusActivityCount_le {L D p : ℕ} (hL : 0 < L) (hD : 2 ≤ D) :
    torusActivityCount L D p ≤ (3 * p + 10) * D ^ (8 * L + 8) := by
  have hDpos : 0 < D := by omega
  have hLpow : L ≤ D ^ L := L.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hD _)
  have hs : L * L ≤ D ^ (2 * L) := by
    simpa only [two_mul, pow_add] using Nat.mul_le_mul hLpow hLpow
  have hn : (D * D) ^ L = D ^ (2 * L) := by rw [← pow_two, ← pow_mul]
  have hn3 : ((D * D) ^ L) ^ 3 = D ^ (6 * L) := by rw [hn, ← pow_mul]; congr 1; omega
  let q := D ^ (8 * L + 8)
  have hgram : L * L * D ^ 8 ≤ q := by
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hDpos (by omega)
  have hrow : L * (L + 3) * ((D * D) ^ L) ^ 3 ≤ 4 * q := by
    rw [hn3]
    have hm : L + 3 ≤ 4 * L := by omega
    calc
      _ ≤ L * (4 * L) * D ^ (6 * L) := by gcongr
      _ = 4 * (L * L * D ^ (6 * L)) := by ring
      _ ≤ 4 * (D ^ (2 * L) * D ^ (6 * L)) := by gcongr
      _ ≤ 4 * q := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hDpos (by omega))
  have hq : D ^ (2 * L) ≤ q := Nat.pow_le_pow_right hDpos (by omega)
  have h1 : 1 ≤ q := Nat.one_le_pow _ _ hDpos
  calc
    torusActivityCount L D p ≤ q * (3 * p + 2) + 4 * q + q + 2 * q + q := by
      unfold torusActivityCount
      rw [hn]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ hgram) (by rw [hn] at hrow; exact hrow)) hq)
        (Nat.mul_le_mul_left _ (hs.trans hq))) h1
    _ = _ := by ring

noncomputable def realProduct : List ℝ → Arithmetic ℝ
  | [] => pure 1
  | x :: xs => do
    let y ← realProduct xs
    WriterT.mk (x * y, Multiplicative.ofAdd 1)

@[simp] theorem run_realProduct (xs : List ℝ) :
    (realProduct xs).run = (xs.prod, Multiplicative.ofAdd xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [realProduct, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      ih, WriterT.run_mk, List.prod_cons, List.length_cons]
    rfl

noncomputable def countedRatio (numerator denominator : Arithmetic ℝ) : Arithmetic ℝ := do
  let num ← numerator
  let den ← denominator
  WriterT.mk (num / den, Multiplicative.ofAdd 1)

theorem run_countedRatio (num den : Arithmetic ℝ) (n d : ℝ) (kn kd : ℕ)
    (hn : num.run = (n, Multiplicative.ofAdd kn)) (hd : den.run = (d, Multiplicative.ofAdd kd)) :
    (countedRatio num den).run = (n / d, Multiplicative.ofAdd (kn + kd + 1)) := by
  simp only [countedRatio, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, hn, hd,
    WriterT.run_mk]
  apply Prod.ext rfl
  change kn + (kd + 1) = kn + kd + 1
  omega

private noncomputable def torusScaleArithmetic (L D p : ℕ) : Arithmetic ℝ := do
  let physical ← realPower p (L * L)
  let virtual ← realPower D (2 * (L * L))
  WriterT.mk (physical * virtual, Multiplicative.ofAdd 1)

private theorem run_torusScaleArithmetic : (torusScaleArithmetic L D p).run =
    (torusWeightScale L D p, Multiplicative.ofAdd (3 * (L * L) + 1)) := by
  simp only [torusScaleArithmetic, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    run_realPower, WriterT.run_mk, torusWeightScale, squareTorus_edge_card]
  congr 1
  change L * L + (2 * (L * L) + 1) = 3 * (L * L) + 1
  omega

/-- Multiply the exact local ratios or run the whole-torus fallback. -/
noncomputable def torusEstimateArithmetic (A : SquareTorusRows L D p) (r : ℕ)
    (atRoot : Fin (L * L) → Arithmetic ℝ) : Arithmetic ℝ := do
  let scale ← torusScaleArithmetic L D p
  let z ← if useLocalPrefix L r then do
    let ratios ← Vector.ofFnM atRoot
    realProduct ratios.toList
    else torusActivityContraction A Finset.univ
  WriterT.mk (scale * z, Multiplicative.ofAdd 1)

def torusEstimateCount (L D p r localCount : ℕ) : ℕ :=
  3 * (L * L) + 1 + (if useLocalPrefix L r then L * L * localCount + L * L
    else torusActivityCount L D p) + 1

theorem run_torusEstimateArithmetic (A : SquareTorusRows L D p) (r k : ℕ)
    (atRoot : Fin (L * L) → Arithmetic ℝ) (h : useLocalPrefix L r = true →
      ∀ i, (atRoot i).run = (torusLocalRatio A i r, Multiplicative.ofAdd k)) :
    (torusEstimateArithmetic A r atRoot).run =
      (torusPrefixEstimate A r, Multiplicative.ofAdd (torusEstimateCount L D p r k)) := by
  rw [torusEstimateArithmetic, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    run_torusScaleArithmetic]
  by_cases hr : useLocalPrefix L r = true
  · have hprod := run_vectorOfFnM atRoot (fun i ↦ torusLocalRatio A i r) (h hr)
    simp only [hr, ite_true, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, hprod,
      Vector.toList_ofFn, run_realProduct, List.length_ofFn, WriterT.run_mk, torusPrefixEstimate,
      torusEstimateCount, Fin.prod_ofFn]
    apply Prod.ext rfl
    change (3 * (L * L) + 1) + (L * L * k + (L * L + 1)) =
      (3 * (L * L) + 1) + (L * L * k + L * L) + 1
    omega
  · simp only [hr, Bool.false_eq_true, ite_false, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
      run_torusActivityContraction, WriterT.run_mk, torusPrefixEstimate, torusEstimateCount,
      torusFullWeight]
    apply Prod.ext rfl
    change (3 * (L * L) + 1) + (torusActivityCount L D p + 1) =
      (3 * (L * L) + 1) + torusActivityCount L D p + 1
    omega

theorem torusEstimateCount_le {L D p : ℕ} (hL : 0 < L) (hD : 2 ≤ D) (r : ℕ) :
    torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1) ≤
      (6 * p + 27) * (L * L) * D ^ (32 * r + 32) := by
  let N := L * L
  let B := D ^ (32 * r + 32)
  have hDpos : 0 < D := by omega
  have hN : 1 ≤ N := Nat.mul_pos hL hL
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hDpos
  have hcore : (if useLocalPrefix L r then N * (2 * torusActivityCount (2 * r + 3) D p + 1) + N
      else torusActivityCount L D p) ≤ (6 * p + 22) * N * B := by
    split
    · have hsmall : torusActivityCount (2 * r + 3) D p ≤ (3 * p + 10) * B := by
        refine (torusActivityCount_le (by omega) hD).trans (Nat.mul_le_mul_left _ ?_)
        exact Nat.pow_le_pow_right hDpos (by omega)
      calc
        _ ≤ N * (2 * ((3 * p + 10) * B) + B) + N * B := by gcongr; exact Nat.le_mul_of_pos_right _ hB
        _ = _ := by ring
    · rename_i hbranch
      have hlarge : L ≤ 4 * r := by
        by_contra! hlt
        exact hbranch (by simp [useLocalPrefix, hlt])
      calc
        _ ≤ (3 * p + 10) * D ^ (8 * L + 8) := torusActivityCount_le hL hD
        _ ≤ (6 * p + 22) * N * B := by
          apply Nat.mul_le_mul
          · exact (by omega : 3 * p + 10 ≤ 6 * p + 22).trans (Nat.le_mul_of_pos_right _ hN)
          · exact Nat.pow_le_pow_right hDpos (by omega)
  have hover : 3 * N + 2 ≤ 5 * N * B :=
    (by omega : 3 * N + 2 ≤ 5 * N).trans (Nat.le_mul_of_pos_right _ hB)
  calc
    torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1) =
        (3 * N + 2) + (if useLocalPrefix L r then N * (2 * torusActivityCount (2 * r + 3) D p + 1) + N
          else torusActivityCount L D p) := by simp only [torusEstimateCount, N]; omega
    _ ≤ 5 * N * B + (6 * p + 22) * N * B := Nat.add_le_add hover hcore
    _ = _ := by dsimp only [N, B]; ring

/-- Runtime in the scale used in `thm:A`. The displayed constant depends
only on the physical and bond dimensions and the two locality constants. -/
theorem torusEstimateCount_polynomial {L D p : ℕ} (hL : 0 < L) (hD : 2 ≤ D)
    {K β ε η : ℝ} (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    let N := L * L
    let r := prefixRadius N K β ε η
    let exponent := 64 * Real.log D / β
    (torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1) : ℝ) ≤
      ((6 * p + 27) * (D : ℝ) ^ 64 * prefixRadiusFactor K β ^ exponent) *
        N * ((N : ℝ) / (ε * η)) ^ exponent := by
  dsimp only
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have h1 := torusEstimateCount_le (p := p) hL hD (prefixRadius (L * L) K β ε η)
  have h2 := prefix_radius_power_le (Nat.mul_pos hL hL) hK hβ hε hε1 hη hη1 hD' 32 32
  have h1' : (torusEstimateCount L D p (prefixRadius (L * L) K β ε η)
      (2 * torusActivityCount (2 * prefixRadius (L * L) K β ε η + 3) D p + 1) : ℝ) ≤
      (6 * (p : ℝ) + 27) * ((L * L : ℕ) : ℝ) *
        (D : ℝ) ^ (32 * prefixRadius (L * L) K β ε η + 32) := by exact_mod_cast h1
  refine h1'.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_mul, ← mul_assoc]
  ring

end PEPSProofs.TorusArithmetic

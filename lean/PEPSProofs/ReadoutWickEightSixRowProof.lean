import PEPSProofs.ReadoutWickEightSixGaugeData
import PEPSProofs.ReadoutWickEightSixCachedOrbit
import PEPSProofs.ReadoutWickEightSixRowCompute

/-! Connect the packed evaluator to the actual real-valued Wick rows. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 4096

attribute [local irreducible] wickEightPackedRelabelingData wickEightSixData
  wickEightSixRepresentative wickEightOrbit wickEightPackedOrbitCodes wickEightSixCachedOrbit
  wickEightPackedDistanceLookupFromInverse

private theorem foldl_pair_add {A : Type*} (f : A → ℕ × ℕ) (xs : List A) (init : ℕ × ℕ) :
    xs.foldl (fun s x ↦ (s.1 + (f x).1, s.2 + (f x).2)) init =
      (init.1 + (xs.map fun x ↦ (f x).1).sum, init.2 + (xs.map fun x ↦ (f x).2).sum) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem packedEdges_sum (s r : WickEightSpin) (k : ℕ) :
    ((wickEightPackedOrbitCodes wickEightPackedRelabelingData (wickEightPermCode r)).dedup.map
      (fun n ↦ 6 ^ (k * (7 - wickEightPackedDistanceLookupFromInverse (wickEightPermCode s.symm) n)))).sum =
      ∑ t ∈ wickEightOrbit r, 6 ^ (k * (7 - wickSpinDistance s t)) := by
  classical
  have horbit : (wickEightOrbitCodes r).toFinset = (wickEightOrbit r).image wickEightPermCode := by
    ext n
    simp only [List.mem_toFinset, Finset.mem_image, mem_wickEightOrbitCodes]
  rw [wickEightPackedOrbitCodes_data_eq, ← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup, horbit, Finset.sum_image (fun _ _ _ _ e ↦ wickEightPermCode_injective e)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [wickEightPackedDistanceLookupFromInverse_code]

private theorem packedEdgeSums_as_list (inverse : ℕ) (targets : List ℕ) :
    wickEightPackedEdgeSums inverse targets =
      ((targets.map fun n ↦ 6 ^ (1 * (7 - wickEightPackedDistanceLookupFromInverse inverse n))).sum,
       (targets.map fun n ↦ 6 ^ (2 * (7 - wickEightPackedDistanceLookupFromInverse inverse n))).sum) := by
  have h := foldl_pair_add (wickEightPackedEdgePair inverse) targets (0, 0)
  simpa only [wickEightPackedEdgeSums, zero_add, wickEightPackedEdgePair, one_mul, ← pow_mul,
    Nat.mul_comm _ 2] using h

private theorem packedEdgeSums_eq (s r : WickEightSpin) :
    wickEightPackedEdgeSums (wickEightPermCode s.symm)
      (wickEightPackedOrbitCodes wickEightPackedRelabelingData (wickEightPermCode r)).dedup =
      (∑ t ∈ wickEightOrbit r, 6 ^ (1 * (7 - wickSpinDistance s t)),
       ∑ t ∈ wickEightOrbit r, 6 ^ (2 * (7 - wickSpinDistance s t))) := by
  rw [packedEdgeSums_as_list, packedEdges_sum s r 1, packedEdges_sum s r 2]

private theorem packedRowTerm_eq (s : WickEightSpin) (j : WickEightSixOrbitIndex) :
    let r := wickEightSixRepresentative j
    let site := 2 ^ (7 - wickSpinLength r)
    let a := wickEightSixNumerator j
    wickEightSixPackedRowTerm (wickEightPermCode s.symm) j =
      (site * a ^ 3 * ∑ t ∈ wickEightOrbit r, 6 ^ (1 * (7 - wickSpinDistance s t)),
       site * a ^ 2 * ∑ t ∈ wickEightOrbit r, 6 ^ (2 * (7 - wickSpinDistance s t))) := by
  intro r site a
  dsimp only [wickEightSixPackedRowTerm]
  rw [wickEightSixCachedOrbit_eq, wickEightPackedLength_code, packedEdgeSums_eq]

/-- Add the independently computed contributions of adjacent target blocks. -/
theorem wickEightSixPackedRows_append (i : WickEightSixOrbitIndex)
    (xs ys : List WickEightSixOrbitIndex) :
    wickEightSixPackedRows i (xs ++ ys) = wickEightSixPackedRows i xs + wickEightSixPackedRows i ys := by
  simp only [wickEightSixPackedRows, List.foldl_append, foldl_pair_add, zero_add, Prod.mk_add_mk]

/-- The two packed sums are the original row numerators. -/
theorem wickEightSixPackedRows_eq (i : WickEightSixOrbitIndex) :
    let s := wickEightSixRepresentative i
    wickEightSixPackedRows i (List.finRange wickEightSixData.size) =
      (wickEightSixOrbitRow 1 s, wickEightSixOrbitRow 2 s) := by
  intro s
  let term := wickEightSixPackedRowTerm (wickEightPermCode s.symm)
  calc
    _ = (∑ j : WickEightSixOrbitIndex, (term j).1, ∑ j : WickEightSixOrbitIndex, (term j).2) := by
      unfold wickEightSixPackedRows
      rw [wickEightPackedInverse_code]
      simpa only [zero_add, ← List.ofFn_id, List.map_ofFn, Function.comp_id, List.sum_ofFn] using
        foldl_pair_add term (List.finRange wickEightSixData.size) (0, 0)
    _ = _ := by simp only [term, packedRowTerm_eq, wickEightSixOrbitRow]

/-- An accepted packed row proves the original two real inequalities for
this representative, uniformly for every bond dimension at least six. -/
theorem wickEightSixPackedRowCheck_sound {d : ℝ} (hd : 6 ≤ d) (i : WickEightSixOrbitIndex)
    (h : wickEightSixPackedRowCheck i = true) :
    let f := wickEightSixGauge wickEightSixWeight
    let s := wickEightSixRepresentative i
    wickEightGaugeRow d f 1 s ≤ (267 / 200 : ℝ) * f s ∧
      wickEightGaugeRow d f 2 s ≤ (521 / 500 : ℝ) * (f s) ^ 2 := by
  have ha := wickEightSixWeight_eq_of_orbit (wickEightOrbit_self (wickEightSixRepresentative i))
  simp only [wickEightSixPackedRowCheck, wickEightSixRowInequalities, wickEightSixPackedRows_eq, wickEightSixOrbitRow_eq,
    ← ha, Bool.and_eq_true, decide_eq_true_eq] at h
  intro f s
  have hrow₁ := wickEightGaugeRow_le_of_six (n := 267) (m := 200) hd wickEightSixWeight
    (by decide : 1 ≤ 2) (by decide) s (by simpa only [pow_one] using h.1)
  refine ⟨?_, wickEightGaugeRow_le_of_six (n := 521) (m := 500) hd wickEightSixWeight (by decide : 2 ≤ 2)
    (by decide) s h.2⟩
  simpa only [f, pow_one, Nat.cast_ofNat] using hrow₁

/-- The two representative checks imply the row hypotheses of the torus
moment bound, for every allowed spin and every real bond dimension at least six. -/
theorem wickEightSixGaugeRows_of_checks {d : ℝ} (hd : 6 ≤ d)
    (h : ∀ i : WickEightSixOrbitIndex, wickEightSixPackedRowCheck i = true) :
    let f := wickEightSixGauge wickEightSixWeight
    (∀ s ∈ wickEightSpinStates, wickEightGaugeRow d f 1 s ≤ (267 / 200 : ℝ) * f s) ∧
      (∀ s ∈ wickEightSpinStates, wickEightGaugeRow d f 2 s ≤ (521 / 500 : ℝ) * f s ^ 2) := by
  intro f
  let R := Finset.univ.image wickEightSixRepresentative
  have hR : R ⊆ wickEightSpinStates := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact wickEightSixRepresentative_mem i
  have hcover (s) (hs : s ∈ wickEightSpinStates) : ∃ t ∈ R, ∃ (p : Equiv.Perm (Fin 4))
      (u : Fin 4 → Equiv.Perm (Fin 2)), s = MulAut.conj (wickEightPairRelabel p u) t := by
    obtain ⟨i, hi⟩ := wickEightSixOrbits_cover hs
    obtain ⟨p, u, hconj⟩ := mem_wickEightOrbit_iff.mp hi
    exact ⟨wickEightSixRepresentative i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, p, u, hconj⟩
  have hinv (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2)) (s : WickEightSpin)
      (_ : s ∈ wickEightSpinStates) : f (MulAut.conj (wickEightPairRelabel p u) s) = f s := by
    unfold f wickEightSixGauge
    rw [wickEightSixWeight_conj]
  constructor
  · have hrows := wickEightGaugeRows_of_representatives d f 1 (267 / 200) R hR hcover hinv (fun _ hs ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      simpa only [pow_one] using (wickEightSixPackedRowCheck_sound hd i (h i)).1)
    simpa only [pow_one] using hrows
  · exact wickEightGaugeRows_of_representatives d f 2 (521 / 500) R hR hcover hinv (fun _ hs ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact (wickEightSixPackedRowCheck_sound hd i (h i)).2)

end PEPSProofs.ReadoutBorn

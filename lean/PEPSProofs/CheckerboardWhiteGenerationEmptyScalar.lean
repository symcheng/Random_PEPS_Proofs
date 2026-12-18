import PEPSProofs.CheckerboardWhiteGenerationActualTariff

/-! At the last arm of a white singleton, the empty prefix has no
spectator. The scalar estimate first lowers the traced-leg profiles
termwise on the nonempty prefixes and then subtracts the exact empty
contribution at those lowered profiles. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
variable (near : A → V → Prop) [DecidableRel near]

def singletonExit (t d : ℕ) (extra : Bool) : ℚ :=
  if extra then endpointWeight false 1 (t + d) else 1

private theorem singletonExit_nonneg (t d : ℕ) (extra : Bool) : 0 ≤ singletonExit t d extra := by
  unfold singletonExit
  split
  · exact white_endpointWeight_nonneg _ _
  · norm_num

/-- The scalar prefix cost for a white singleton and a fixed scalar
exit subset, before multiplying the next arm's own scalar tariff. -/
def whiteSingletonScalarChoice (trace : V → ℕ) (extra : V → Bool) (choice : ArmChoices near) : ℚ :=
  (∏ a, 1 / (6 : ℚ) ^ (Fintype.card {v : V // near a v} - (choice a).card)) *
    ∏ v, let d := Fintype.card {a : A // near a v}
      let j := (armArrivalEquiv near choice v).card
      beta false j (trace v + (d - j)) * singletonExit (trace v) d (extra v)

private theorem whiteSingletonScalarChoice_le (trace lower : V → ℕ) (extra : V → Bool)
    (hTrace : ∀ v, lower v ≤ trace v)
    (hCut : ∀ v, trace v + Fintype.card {a : A // near a v} ≤ 4)
    (hExtra : ∀ v, extra v = true → 1 + (trace v + Fintype.card {a : A // near a v}) ≤ 4)
    (choice : ArmChoices near) :
    whiteSingletonScalarChoice near trace extra choice ≤ whiteSingletonScalarChoice near lower extra choice := by
  unfold whiteSingletonScalarChoice
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
  · let d := Fintype.card {a : A // near a v}
    let j := (armArrivalEquiv near choice v).card
    have hj : j ≤ d := Finset.card_le_univ _
    have hd : trace v + d ≤ 4 := hCut v
    change 0 ≤ beta false j (trace v + (d - j)) * singletonExit (trace v) d (extra v)
    exact mul_nonneg (white_beta_pos (by omega)).le (singletonExit_nonneg _ _ _)
  · let d := Fintype.card {a : A // near a v}
    let j := (armArrivalEquiv near choice v).card
    have hj : j ≤ d := Finset.card_le_univ _
    have hd : trace v + d ≤ 4 := hCut v
    have hl := hTrace v
    have hBeta := white_beta_trace_antitone (s := j)
      (t := lower v + (d - j)) (t' := trace v + (d - j)) (by omega) (by omega)
    have hExit : singletonExit (trace v) d (extra v) ≤ singletonExit (lower v) d (extra v) := by
      by_cases h : extra v = true
      · simp only [singletonExit, h, ite_true]
        exact white_endpointWeight_trace_antitone (Nat.add_le_add_right hl d) (hExtra v h)
      · simp [singletonExit, h]
    change beta false j (trace v + (d - j)) * singletonExit (trace v) d (extra v) ≤
      beta false j (lower v + (d - j)) * singletonExit (lower v) d (extra v)
    exact mul_le_mul hBeta hExit (singletonExit_nonneg _ _ _) (white_beta_pos (by omega)).le

private theorem sum_whiteSingletonScalarChoice_eq_prod (trace : V → ℕ) (extra : V → Bool) :
    (∑ choice, whiteSingletonScalarChoice near trace extra choice) =
      ∏ v, terminalSum (beta false) 0 (trace v) (Fintype.card {a : A // near a v}) *
        singletonExit (trace v) (Fintype.card {a : A // near a v}) (extra v) := by
  have h := sum_armChoices_profile_eq_prod near (fun _ => 0) trace
    (fun v s t => beta false s t * singletonExit (trace v) (Fintype.card {a : A // near a v}) (extra v))
  simpa only [whiteSingletonScalarChoice, terminalSum_eq_range, zero_add, Finset.sum_mul, mul_assoc] using h

private theorem whiteSingletonScalarChoice_empty (trace : V → ℕ) (extra : V → Bool) :
    whiteSingletonScalarChoice near trace extra (fun _ => ∅) =
      (∏ a, 1 / (6 : ℚ) ^ Fintype.card {v : V // near a v}) *
        ∏ v, singletonExit (trace v) (Fintype.card {a : A // near a v}) (extra v) := by
  have hEmpty (v : V) : armArrivalEquiv near (fun _ => ∅) v = ∅ := by
    ext a
    simp only [mem_armArrivalEquiv, Finset.notMem_empty]
  simp [whiteSingletonScalarChoice, hEmpty, beta]

/-- Bound only the nonempty prefixes. In particular the omitted factor
subtracted on the right is the one at the lower traced-leg profiles. -/
theorem sum_whiteSingletonScalar_le_sub_empty (trace lower incident : V → ℕ) (extra : V → Bool)
    (hTrace : ∀ v, lower v ≤ trace v) (hCap : ∀ v, lower v ≤ 4 - incident v)
    (hCut : ∀ v, trace v + Fintype.card {a : A // near a v} ≤ 4)
    (hExtra : ∀ v, extra v = true → 1 + (trace v + Fintype.card {a : A // near a v}) ≤ 4)
    (useFar : Bool := false) :
    (∑ choice ∈ Finset.univ.erase (fun _ => ∅), whiteSingletonScalarChoice near trace extra choice) ≤
      (∏ v, recipientScalarFactor useFar 0 (lower v) (lower v) (incident v) (Fintype.card {a : A // near a v}) (extra v)) -
        (∏ a, 1 / (6 : ℚ) ^ Fintype.card {v : V // near a v}) *
          ∏ v, singletonExit (lower v) (Fintype.card {a : A // near a v}) (extra v) := by
  have hEmpty : (fun _ => ∅ : ArmChoices near) ∈ Finset.univ := Finset.mem_univ _
  calc
    _ ≤ ∑ choice ∈ Finset.univ.erase (fun _ => ∅), whiteSingletonScalarChoice near lower extra choice :=
      Finset.sum_le_sum fun choice _ =>
        whiteSingletonScalarChoice_le near trace lower extra hTrace hCut hExtra choice
    _ = (∏ v, terminalSum (beta false) 0 (lower v) (Fintype.card {a : A // near a v}) *
          singletonExit (lower v) (Fintype.card {a : A // near a v}) (extra v)) -
        (∏ a, 1 / (6 : ℚ) ^ Fintype.card {v : V // near a v}) *
          ∏ v, singletonExit (lower v) (Fintype.card {a : A // near a v}) (extra v) := by
      rw [Finset.sum_erase_eq_sub hEmpty, sum_whiteSingletonScalarChoice_eq_prod,
        whiteSingletonScalarChoice_empty]
    _ ≤ _ := by
      apply sub_le_sub_right
      refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
      · apply mul_nonneg _ (singletonExit_nonneg _ _ _)
        rw [terminalSum_eq_range]
        refine Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) ?_
        have hjLe := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcv := hCut v
        have htv := hTrace v
        exact (white_beta_pos (by omega)).le
      · simpa only [Nat.zero_add, Nat.lt_irrefl, decide_false, endpointWeight, ↓reduceIte,
          div_one, singletonExit] using
          (recipientScalarFactor_ge_terminal useFar (s := 0) (t := lower v) (h := lower v)
            (arms := incident v) (d := Fintype.card {a : A // near a v}) (extra v)
            (by simp) (by simpa only [Nat.zero_add] using hCap v))

theorem recipientScalarFactor_zero_trace (useFar : Bool) (s t h arms d : ℕ) (extra : Bool) :
    recipientScalarFactor useFar 0 s h arms d extra =
      recipientScalarFactor useFar 0 t h arms d extra := by
  simp [recipientScalarFactor]

end PEPSProofs.CheckerboardWhiteGeneration

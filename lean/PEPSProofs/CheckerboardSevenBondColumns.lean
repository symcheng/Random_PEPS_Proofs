import PEPSProofs.CheckerboardSevenBondCertificate

/-! Executable column enumeration and row sums. The exact filter agrees with the open-chain event. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable {h : ℕ}

abbrev State (h : ℕ) := Fin (2 ^ h)

/-- Top bit first, in the order of the manuscript matrices. -/
def stateIndex (h : ℕ) : Column h ≃ State h :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

theorem stateIndex_eq (x : Column h) : stateIndex h x = columnNumber x := by
  rfl

def stateFits (a : Observation h) (u : State h) : Bool :=
  (List.finRange h).all fun i ↦
    decide (a i = 2 ∨ a i = ((stateIndex h).symm u i).castSucc)

def choices (a : Observation h) : List (State h) :=
  (List.finRange (2 ^ h)).filter (stateFits a)

theorem mem_choices (a : Observation h) (u : State h) :
    u ∈ choices a ↔ (stateIndex h).symm u ∈ compatibleSet a := by
  simp [choices, stateFits, List.all_eq_true, compatibleSet, agrees]

theorem index_choice (a : Observation h) (x : Column h) :
    stateIndex h x ∈ choices a ↔ x ∈ compatibleSet a := by
  rw [mem_choices, Equiv.symm_apply_apply]

theorem sum_choices {R : Type*} [AddCommMonoid R] (a : Observation h) (f : State h → R) :
    ((choices a).map f).sum = ∑ x ∈ compatibleSet a, f (stateIndex h x) := by
  have hn : (choices a).Nodup := (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ hn]
  symm
  exact Finset.sum_bij' (fun x _ ↦ stateIndex h x) (fun u _ ↦ (stateIndex h).symm u)
    (fun x hx ↦ List.mem_toFinset.mpr ((index_choice a x).mpr hx))
    (fun u hu ↦ (mem_choices a u).mp (List.mem_toFinset.mp hu))
    (fun x _ ↦ Equiv.symm_apply_apply _ x) (fun u _ ↦ Equiv.apply_symm_apply _ u)
    (fun _ _ ↦ rfl)

theorem sum_states {R : Type*} [AddCommMonoid R] (f : State h → R) :
    ((List.finRange (2 ^ h)).map f).sum = ∑ x : Column h, f (stateIndex h x) := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), Equiv.sum_comp]
  have hall : (List.finRange (2 ^ h)).toFinset = Finset.univ := by ext; simp
  rw [hall]

variable (i : Fin 12)

def entry (i : Fin 12) (c : Bool) (u v : State (stripHeight i)) :=
  let n := finProdFinEquiv (u, v)
  let z := (stripMatrices i)[n.val]'(by rw [matrix_size]; exact n.isLt)
  if c then z.2 else z.1

theorem entry_index (c : Bool) (x y : Column (stripHeight i)) :
    entry i c (stateIndex _ x) (stateIndex _ y) = letterWeight i c x y := by
  rw [stateIndex_eq, stateIndex_eq]
  rfl

def rowWeight (c : Bool) (u : State (stripHeight i)) :=
  ((List.finRange (2 ^ stripHeight i)).map (entry i c u)).sum

def restrictedWeight (c : Bool) (u : State (stripHeight i)) (b : Observation (stripHeight i)) :=
  ((choices b).map (entry i c u)).sum

theorem rowWeight_cast (c : Bool) (x : Column (stripHeight i)) :
    (rowWeight i c (stateIndex _ x) : ℝ) = ∑ y, (letterWeight i c x y : ℝ) := by
  simp only [rowWeight, sum_states, entry_index, Nat.cast_sum]

theorem restrictedWeight_cast (c : Bool) (x : Column (stripHeight i))
    (b : Observation (stripHeight i)) :
    (restrictedWeight i c (stateIndex _ x) b : ℝ) =
      ∑ y ∈ compatibleSet b, (letterWeight i c x y : ℝ) := by
  simp only [restrictedWeight, sum_choices, entry_index, Nat.cast_sum]

theorem rowWeight_pos (c : Bool) (x : Column (stripHeight i)) :
    0 < (rowWeight i c (stateIndex _ x) : ℝ) := by
  rw [rowWeight_cast]
  exact Finset.sum_pos (fun y _ ↦ by exact_mod_cast letterWeight_pos i c x y)
    Finset.univ_nonempty

def endQ (c : Bool) (u : State (stripHeight i)) (b : Observation (stripHeight i)) : ℚ :=
  (restrictedWeight i c u b : ℚ) / rowWeight i c u

theorem endQ_cast (c : Bool) (x : Column (stripHeight i)) (b : Observation (stripHeight i)) :
    (endQ i c (stateIndex _ x) b : ℝ) = endWeight (sevenStrips i).kernel c x b := by
  rw [endQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, rowWeight_cast,
    restrictedWeight_cast, Finset.sum_div]
  rfl

/-- The first row normalizer cancels between the conditioned numerator
and denominator. The second row still has its own exact normalizer. -/
def nextQ (c : Bool) (b t : Observation (stripHeight i)) (u : State (stripHeight i)) : ℚ :=
  ((choices b).map fun v ↦ (entry i c u v : ℚ) * endQ i (!c) v t).sum /
    restrictedWeight i c u b

theorem nextQ_cast (c : Bool) (b t : Observation (stripHeight i))
    (x : Column (stripHeight i)) :
    (nextQ i c b t (stateIndex _ x) : ℝ) = nextProbability (sevenStrips i).kernel c b t x := by
  rw [nextQ, sum_choices, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  simp only [Rat.cast_mul, Rat.cast_natCast, entry_index, endQ_cast]
  delta nextProbability
  rw [← div_div_div_cancel_right₀ (rowWeight_pos i c x).ne', Finset.sum_div,
    ← endQ_cast i c x b, endQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_div_right_comm, rowWeight_cast]
  rfl

end PEPSProofs.ReadoutBorn.CheckerboardSeven

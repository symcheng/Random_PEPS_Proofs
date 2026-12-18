import PEPSProofs.CheckerboardSevenBondVisible

/-! Certificates made entirely from cut geometry, membership, and numerical comparisons. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
open SevenDimerCertificate
variable {H B C R U W : Finset (TorusVertex L L)} {black : TorusVertex L L → Bool}
  {p q : TorusVertex L L → ℕ} {A Z a z : ℝ≥0∞} {k : ℕ}

/-- A cover is independent of the Gaussian sample and the outcome history.
Its order can differ from the route that supplied the two budgets. -/
inductive Cover (H B : Finset TV) : Finset TV → Finset TV → ℝ≥0∞ → ℝ≥0∞ → Prop
  | empty {T : Finset TV} : Cover H B T T 1 1
  | single {T : Finset TV} {x : TV} {i : Fin 3} {d : Bool}
      (hx : x ∉ T) (hi : supportDegree Γ T x = i.val + 2) (hd : x ∈ H → d = true) :
      Cover H B T (insert x T) (singleCost d i) (singleCost false i)
  | pair {T : Finset TV} {x v : TV} {i j : Fin 3}
      (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
      (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1) :
      Cover H B T (insert x (insert v T)) (ballPairCost i j)
        (ENNReal.ofReal (joinedTrace i j : ℝ))
  | unmeasured {T : Finset TV} {x : TV} {i : Fin 3}
      (ht : x ∈ B → x ∉ H) (hx : x ∉ T) (hi : supportDegree Γ T x = i.val + 2)
      (hc : i.val ≤ 1) :
      Cover H B T (insert x T) (blackPrice i 1) (tracePrice i 1)
  | unmeasuredPair {T : Finset TV} {x v : TV} {i j : Fin 3} {k : ℕ}
      (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
      (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
      (hn : 0 < i.val + j.val) (hk : 0 < k) (hc : k + i.val ≤ 2)
      (ht : x ∈ B → x ∉ H ∧ k = 1) :
      Cover H B T (insert x (insert v T))
        (ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) k : ℝ))
        (ENNReal.ofReal (tracedTarget (dimerBlock i j) k : ℝ))
  | off {T : Finset TV} {x : TV} {i : Fin 3} (ho : x ∉ B) (hx : x ∉ T)
      (hi : supportDegree Γ T x = i.val + 2) :
      Cover H B T (insert x T) 1 (singleCost false i)
  | offPair {T : Finset TV} {x v : TV} {i j : Fin 3}
      (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
      (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
      (ho : x ∉ B) :
      Cover H B T (insert x (insert v T)) (singleCost false j)
        (ENNReal.ofReal (joinedTrace i j : ℝ))
  | tracedPair {T : Finset TV} {x v : TV} {i j : Fin 3}
      (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
      (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
      (ht : x ∈ B → x ∉ H) :
      Cover H B T (insert x (insert v T)) (ENNReal.ofReal (joinedTrace i j : ℝ))
        (ENNReal.ofReal (joinedTrace i j : ℝ))
  | append {T U W : Finset TV} {a z A Z : ℝ≥0∞}
      (front : Cover H B T U A Z) (back : Cover H B U W a z) :
      Cover H B T W (a * A) (z * Z)
  | weaken {T W : Finset TV} {a z A Z : ℝ≥0∞}
      (cover : Cover H B T W a z) (ha : a ≤ A) (hz : z ≤ Z) :
      Cover H B T W A Z

theorem Cover.subset (h : Cover H B T W a z) : T ⊆ W := by
  induction h with
  | empty => exact Finset.Subset.refl _
  | single | off | unmeasured => exact Finset.subset_insert _ _
  | pair | offPair | tracedPair | unmeasuredPair => exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  | append _ _ ih ih' => exact ih.trans ih'
  | weaken _ _ _ ih => exact ih

theorem Cover.sound (h : Cover H B T W a z) (y : H → Fin 2) :
    afterSeed Γ H y B T W a z := by
  induction h with
  | empty => exact afterSeed_empty H y B _
  | single hx hi hd => exact single_block H y B _ hx hi hd
  | pair hx hv ha hw hi hj => exact joined_block y B hx hv ha hw hi hj
  | unmeasured ht hx hi hc => exact unmeasured_single y ht hx hi hc
  | unmeasuredPair hx hv ha hw hi hj hn hk hc ht =>
    exact unmeasured_pair y hx hv ha hw hi hj hn hk hc ht
  | off ho hx hi => exact outside_single y ho hx hi
  | offPair hx hv ha hw hi hj ho =>
    refine ⟨?_, trace_joined hx hv ha hi hj⟩
    rw [Finset.insert_comm]
    exact outside_pair y hx hv ha hj ho (dark := false) (fun h ↦ (hw h).elim) le_rfl
  | tracedPair hx hv ha hw hi hj ht =>
    exact ⟨both_traced y hx hv ha hw hi hj ht, trace_joined hx hv ha hi hj⟩
  | append h h' ih ih' => exact attach_block h.subset h'.subset ih ih'
  | weaken _ ha hz ih => exact afterSeed_weaken ih ha hz

theorem Cover.receive (hx : x ∉ T) (hv : v ∉ insert x T) (ha : (Γ).Adj v x) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 2) (hj : supportDegree Γ (insert x T) v = j.val + 2)
    (hk : 0 < k) (hc : k + i.val ≤ 2) :
    Cover H B T (insert v (insert x T))
      (singleCost false j * blackPrice i k) (singleCost false j * tracePrice i k) := by
  have hr : i.val ≤ 1 := by omega
  have he : supportDegree Γ T x = (nextSlot i hr).val + 1 := hi
  have hv' : v ∉ T := fun h ↦ hv (Finset.mem_insert_of_mem h)
  obtain ⟨ha', hz'⟩ := joined_prices i j hr hc
  rw [Finset.insert_comm]
  exact .weaken (.pair hx hv' ha.symm hw he (donor_degree hx ha.symm hj)) ha' hz'

/-- The price on the left is for the original white singleton followed by
the black recipient. Both variables are integrated on the same two-site cut. -/
theorem receive_single (y : H → Fin 2) (B : Finset TV)
    (hx : x ∉ T) (hv : v ∉ insert x T) (ha : (Γ).Adj v x) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 2) (hj : supportDegree Γ (insert x T) v = j.val + 2)
    {k : ℕ} (hk : 0 < k) (hc : k + i.val ≤ 2) :
    afterSeed Γ H y B T (insert v (insert x T))
      (singleCost false j * blackPrice i k) (singleCost false j * tracePrice i k) := by
  exact (Cover.receive (B := B) hx hv ha hw hi hj hk hc).sound y

theorem joined_le_uniform (i j : Fin 3) :
    ENNReal.ofReal (joinedTrace i j : ℝ) ≤ tracePairCost := by
  have h : ∀ i j, joinedTrace i j ≤ (11384288 / 10000000 : ℚ) := by decide +kernel
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h i j)

theorem Cover.free {b : CheckerboardSevenBlock} (hH : ∀ w ∈ H, black w = true)
    (hm : Move black W p T q b k) (hk : k = 0) :
    Cover H B T W (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  cases hm with
  | dark hx _ hi =>
    rw [hk]
    exact .single hx hi (d := true) (fun _ ↦ rfl)
  | @light T p v w i hv hl hi _ _ _ =>
    exact .single hv hi (d := false) (fun h ↦ (Bool.false_ne_true (hl.symm.trans (hH v h))).elim)
  | @pair T p x v w i j hx hv ha _ hl hi hj _ _ _ =>
    rw [hk]
    have hw : v ∉ H := fun h ↦ Bool.false_ne_true (hl.symm.trans (hH v h))
    exact .weaken (.pair hx hv ha hw hi hj) le_rfl (joined_le_uniform i j)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

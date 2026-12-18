import PEPSProofs.CheckerboardSevenBondFusedCut

/-! Positive receipts with no selected physical row in the ball. -/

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
variable {H B : Finset (TorusVertex L L)}

theorem dark_trace_budget (i : Fin 3) (hi : i.val ≤ 1) :
    singleCost false i ≤ blackPrice i 1 ∧ singleCost false i = tracePrice i 1 := by
  have h : ∀ i : Fin 3, i.val ≤ 1 →
      checkerboardSevenInverseEndpoint (singleBlock false i) 0 ≤
        checkerboardSevenInverseEndpoint (.inl i) 1 := by decide +kernel
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast h i hi), rfl⟩

theorem outside_single (y : H → Fin 2) (ho : x ∉ B) (hx : x ∉ T)
    (hi : supportDegree Γ T x = i.val + 2) :
    afterSeed Γ H y B T (insert x T) 1 (singleCost false i) := by
  refine ⟨?_, (single_block H y B T hx hi (dark := true) (fun _ ↦ rfl)).2⟩
  have he : B ∩ (Finset.univ \ insert x T) = B ∩ (Finset.univ \ T) := by
    ext u
    by_cases hu : u = x <;> simp [hu, ho]
  rw [he]
  exact sharp_enlarge (by simp : T \ T ⊆ insert x T \ T)
    (afterSeed_empty H y B T).1

theorem unmeasured_single (y : H → Fin 2) (ht : x ∈ B → x ∉ H) (hx : x ∉ T)
    (hi : supportDegree Γ T x = i.val + 2) (h : i.val ≤ 1) :
    afterSeed Γ H y B T (insert x T) (blackPrice i 1) (tracePrice i 1) := by
  obtain ⟨ha, hz⟩ := dark_trace_budget i h
  by_cases hb : x ∈ B
  · exact afterSeed_weaken (single_block H y B T hx hi (dark := false)
      (fun hm ↦ (ht hb hm).elim)) ha hz.le
  exact afterSeed_weaken (outside_single y hb hx hi) ((singleCost_order i).1.trans ha) hz.le

theorem traced_receipt_table :
    ∀ i j k : Fin 3, 0 < i.val + j.val → 0 < k.val → k.val + i.val ≤ 2 →
      let b := dimerBlock i j
      joinedTrace i j ≤ tracedTarget b k ∧
      checkerboardSevenInverseEndpoint (singleBlock false j) 0 ≤
        checkerboardSevenInverseEndpoint b k ∧
      (k = 1 → joinedTrace i j ≤ checkerboardSevenInverseEndpoint b k) := by
  decide +kernel

theorem unmeasured_pair (y : H → Fin 2) (hx : x ∉ T) (hv : v ∉ T)
    (ha : (Γ).Adj x v) (hw : v ∉ H) (hi : supportDegree Γ T x = i.val + 1)
    (hj : supportDegree Γ T v = j.val + 1) (hn : 0 < i.val + j.val)
    {k : ℕ} (hk : 0 < k) (hc : k + i.val ≤ 2) (ht : x ∈ B → x ∉ H ∧ k = 1) :
    afterSeed Γ H y B T (insert x (insert v T))
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) k : ℝ))
      (ENNReal.ofReal (tracedTarget (dimerBlock i j) k : ℝ)) := by
  obtain ⟨hz, ho, hp⟩ := traced_receipt_table i j ⟨k, by omega⟩ hn hk hc
  refine ⟨?_, ReadoutCutRatioMoment.mono_cost (trace_joined hx hv ha hi hj)
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast hz))⟩
  by_cases hb : x ∈ B
  · have he : (⟨k, by omega⟩ : Fin 3) = 1 := Fin.ext (ht hb).2
    exact ReadoutCutRatioMoment.mono_cost (both_traced y hx hv ha hw hi hj (fun h ↦ (ht h).1))
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hp he))
  rw [Finset.insert_comm]
  exact outside_pair y hx hv ha hj hb (dark := false) (fun h ↦ (hw h).elim)
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast ho))

end PEPSProofs.ReadoutBorn.CheckerboardSeven

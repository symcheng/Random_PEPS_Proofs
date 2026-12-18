import PEPSProofs.CheckerboardSevenBondFields

/-! Sharp binary physical weights for four independently oriented root insertions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {B S : Finset V} {r : V}

def effects (h : V → Option (Fin 2)) (r : V) (a : Fin 2) (k : Fin 4 → Fin 2) :=
  weightsEight (fun j ↦ wickRootWeights 0 h r a (k j))

omit [Fintype V] in
theorem effects_sum (h : V → Option (Fin 2)) (r : V) (a : Fin 2) (k : Fin 4 → Fin 2) :
    ∀ v j, ∑ s, effects h r a k v j s = 1 := by
  have H (i : Fin 4) (v : V) (j : Fin 2) := sum_wickRootWeights 0 h r v a (k i) j
  exact sum_wickJoinWeights (sum_wickJoinWeights (H 0) (H 1)) (sum_wickJoinWeights (H 2) (H 3))

omit [Fintype V] [LinearOrder V] in
theorem weightsEight_slot (w : Fin 4 → V → Fin 2 → Fin 2 → ℝ) (v : V) (j : Fin 8) :
    ∃ i b, weightsEight w v j = w i v b := by
  refine @Fin.addCases 4 4 (fun j ↦ ∃ i b, weightsEight w v j = w i v b) ?_ ?_ j
  · intro t
    refine @Fin.addCases 2 2 (fun j ↦ ∃ i b, weightsEight w v (Fin.castAdd 4 j) = w i v b) ?_ ?_ t
    · exact fun b ↦ ⟨0, b, by simp only [weightsEight, wickJoinWeights, Fin.append_left]⟩
    exact fun b ↦ ⟨1, b, by simp only [weightsEight, wickJoinWeights, Fin.append_left, Fin.append_right]⟩
  intro t
  refine @Fin.addCases 2 2 (fun j ↦ ∃ i b, weightsEight w v (Fin.natAdd 4 j) = w i v b) ?_ ?_ t
  · exact fun b ↦ ⟨2, b, by simp only [weightsEight, wickJoinWeights, Fin.append_right, Fin.append_left]⟩
  exact fun b ↦ ⟨3, b, by simp only [weightsEight, wickJoinWeights, Fin.append_right]⟩

omit [Fintype V] in
theorem effects_nonneg (h : V → Option (Fin 2)) (r : V) (a : Fin 2) (k : Fin 4 → Fin 2)
    (v : V) (j : Fin 8) (s : Fin 2) : 0 ≤ effects h r a k v j s := by
  obtain ⟨i, b, he⟩ := weightsEight_slot (fun t ↦ wickRootWeights 0 h r a (k t)) v j
  rw [effects, he, wickRootWeights]
  split
  · simp only [flipWeight, sub_zero]
    split <;> norm_num
  exact effectWeight_nonneg le_rfl (by norm_num) _ _ _

omit [Fintype V] in
theorem effects_trace (h : V → Option (Fin 2)) (r : V) (a : Fin 2) (k : Fin 4 → Fin 2)
    {v : V} (hv : v ≠ r) (ht : h v = none) (j : Fin 8) :
    effects h r a k v j = fun _ ↦ 1 / 2 := by
  obtain ⟨i, b, he⟩ := weightsEight_slot (fun t ↦ wickRootWeights 0 h r a (k t)) v j
  rw [effects, he]
  funext s
  simp only [wickRootWeights, hv, false_and, ite_false, effectWeight, ht, Option.elim_none]

def sitePrice (h : V → Option (Fin 2)) (r v : V) (σ : WickEightSpin) : ℝ :=
  if v ≠ r ∧ h v = none then (1 / 2 : ℝ) ^ wickSpinLength σ else 1

omit [Fintype V] in
theorem coeff_price (h : V → Option (Fin 2)) (r : V) (a : Fin 2) (k : Fin 4 → Fin 2)
    (v : V) (T : Finset (Fin 8)) (π : Equiv.Perm T) (hp : π.support = Finset.univ) :
    ‖wickReplicaCoefficient (effects h r a k v) T π‖ ≤
      sitePrice h r v (Equiv.Perm.ofSubtype π) := by
  have hn (j : T) (s : Fin 2) := effects_nonneg h r a k v j.val s
  rw [wickReplicaCoefficient, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wickMixedPhysicalFactor_nonneg hn π), sitePrice]
  split
  · rename_i ht
    have he (j : T) := effects_trace h r a k ht.1 ht.2 j.val
    rw [show (fun j : T ↦ effects h r a k v j.val) = fun _ _ ↦ 1 / 2 from funext he,
      wickSpinLength_ofSubtype]
    exact (wickPhysicalFactor_traced π).le
  exact wickMixedPhysicalFactor_le_one hn (fun j ↦ effects_sum h r a k v j.val) π

def price (h : V → Option (Fin 2)) (r : V) (σ : V → WickEightSpin) :=
  ∏ v, sitePrice h r v (σ v)

theorem price_nonneg (h : V → Option (Fin 2)) (r : V) (σ : V → WickEightSpin) :
    0 ≤ price h r σ := by
  refine Finset.prod_nonneg fun v _ ↦ ?_
  unfold sitePrice
  split <;> positivity

theorem physical_price (h : V → Option (Fin 2)) (a : Fin 2) (k : Fin 4 → Fin 2)
    (m : FourMasks B S r) (π : Spins m) (hs : survives m π) :
    ‖physical (effects h r a k) m π‖ ≤ price h r (spinField m π) := by
  rw [physical, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun v _ ↦ coeff_price h r a k v (combined m v) (π v) (hs v)

theorem masks_price (hr : r ∈ S) (h : V → Option (Fin 2)) (a : Fin 2) (k : Fin 4 → Fin 2)
    (g : (V → WickEightSpin) → ℂ) :
    ‖∑ m : FourMasks B S r, ∑ π : Spins m,
      physical (effects h r a k) m π * g (spinField m π)‖ ≤
      ∑ σ ∈ wickEightSupportFields S, price h r σ * ‖g σ‖ := by
  refine field_sum_le hr _ g (fun σ ↦ price h r σ * ‖g σ‖)
    (fun σ ↦ mul_nonneg (price_nonneg _ _ σ) (norm_nonneg _)) ?_
  intro m π hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (physical_price h a k m π hs) (norm_nonneg _)

end PEPSProofs.ReadoutBorn.CheckerboardSeven

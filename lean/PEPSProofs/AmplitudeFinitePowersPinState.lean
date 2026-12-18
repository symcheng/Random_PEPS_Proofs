import PEPSProofs.AmplitudeFinitePowersPinLabels
import PEPSProofs.AmplitudeFinitePowersSwap

/-! Sum over both copies of the internal bonds before applying swaps to the open labels. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}

abbrev CoreLabels (G : SimpleGraph V) (O : Finset V) (D : ℕ) :=
  {e : Edge G // ¬¬(e.val.1 ∈ O ∧ e.val.2 ∈ O)} → Fin D × Fin D

def pinSplit (O : Finset V) : ReplicaLabels G D ≃ PinLabels G O D × CoreLabels G O D :=
  Equiv.piEquivPiSubtypeProd (fun e : Edge G ↦ ¬(e.val.1 ∈ O ∧ e.val.2 ∈ O)) _

def insideWeight (X : SiteRows G D 1) (O : Finset V) (x : ReplicaLabels G D) : ℂ :=
  ∏ v ∈ O, X v 0 (replicaAtSite v x).1 * X v 0 (replicaAtSite v x).2

def pinState (X : SiteRows G D 1) (O : Finset V) (i : PinLabels G O D) : ℂ :=
  ∑ u : CoreLabels G O D, insideWeight X O ((pinSplit O).symm (i, u))

def fixedField (X : SiteRows G D 1) (O A : Finset V) : ReplicaOperators G D :=
  fun v ↦ if v ∈ O then replicaTensor (activeGram X v) (activeGram X v) else swapProfile A v

omit [Fintype V] in
theorem inside_prod (X : SiteRows G D 1) (O : Finset V) (x y : ReplicaLabels G D) :
    (∏ v ∈ O, replicaTensor (activeGram X v) (activeGram X v)
      (replicaAtSite v x) (replicaAtSite v y)) = insideWeight X O x * conj (insideWeight X O y) := by
  rw [insideWeight, insideWeight, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [activeGram, replicaTensor]
  ring

theorem pin_prod (O A : Finset V) (x y : ReplicaLabels G D) :
    (∏ v ∈ Oᶜ, swapProfile A v (replicaAtSite v x) (replicaAtSite v y)) =
      if pinLabels O y = pinPerm O A (pinLabels O x) ∧ agreesOn (pinCut G O A) (pinLabels O x)
      then 1 else 0 := by
  simp_rw [swapProfile_iff]
  by_cases h : ∀ v ∉ O, ∀ e : IncidentEdge G v, y e.val = flipAt A v (x e.val)
  · rw [ite_eq_left ((pin_constraints O A x y).mp h)]
    exact Finset.prod_eq_one fun v hv ↦ ite_eq_left (h _ (Finset.mem_compl.mp hv))
  rw [ite_eq_right (mt (pin_constraints O A x y).mpr h)]
  push Not at h
  obtain ⟨v, hv, e, he⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_compl.mpr hv) (ite_eq_right fun hh ↦ he (hh e))

theorem field_entry (X : SiteRows G D 1) (O A : Finset V) (x y : ReplicaLabels G D) :
    (∏ v, fixedField X O A v (replicaAtSite v x) (replicaAtSite v y)) =
      if pinLabels O y = pinPerm O A (pinLabels O x) ∧ agreesOn (pinCut G O A) (pinLabels O x)
      then insideWeight X O x * conj (insideWeight X O y) else 0 := by
  have he (v : V) : fixedField X O A v (replicaAtSite v x) (replicaAtSite v y) =
      if v ∈ O then replicaTensor (activeGram X v) (activeGram X v)
        (replicaAtSite v x) (replicaAtSite v y)
      else swapProfile A v (replicaAtSite v x) (replicaAtSite v y) := by
    by_cases hv : v ∈ O <;> simp [fixedField, hv]
  simp_rw [he]
  rw [prod_selection O, inside_prod, pin_prod, mul_ite, mul_one, mul_zero]

theorem field_group (X : SiteRows G D 1) (O A : Finset V) :
    replicaContraction (fixedField X O A) = ∑ i : PinLabels G O D,
      if agreesOn (pinCut G O A) i then pinState X O i * conj (pinState X O (pinPerm O A i))
      else 0 := by
  let E := pinSplit (G := G) (D := D) O
  have hp (i : PinLabels G O D) (u : CoreLabels G O D) :
      pinLabels O (E.symm (i, u)) = i := congrArg Prod.fst (E.apply_symm_apply (i, u))
  unfold replicaContraction
  simp_rw [field_entry]
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : agreesOn (pinCut G O A) i
  · rw [ite_eq_left hi, pinState, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hp, hi, and_true, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, pinState, map_sum, Finset.mul_sum]
    rfl
  · simp [hp, hi]

theorem pinState_congr (X : SiteRows G D 1) {i j : PinLabels G O D}
    (h : ∀ e : PinEdge G O, edgeTouches O e.val → i e = j e) :
    pinState X O i = pinState X O j := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v hv ↦ ?_
  have he (e : IncidentEdge G v) :
      (pinSplit O).symm (i, u) e.val = (pinSplit O).symm (j, u) e.val := by
    by_cases hp : ¬edgeInside O e.val
    · exact (congrFun (congrArg Prod.fst ((pinSplit O).apply_symm_apply (i, u))) ⟨e.val, hp⟩).trans
        ((h _ (incidentToTouch (U := O) ⟨v, hv⟩ e).property).trans
          (congrFun (congrArg Prod.fst ((pinSplit O).apply_symm_apply (j, u))) ⟨e.val, hp⟩).symm)
    · exact (congrFun (congrArg Prod.snd ((pinSplit O).apply_symm_apply (i, u))) ⟨e.val, hp⟩).trans
        (congrFun (congrArg Prod.snd ((pinSplit O).apply_symm_apply (j, u))) ⟨e.val, hp⟩).symm
  have hs : replicaAtSite v ((pinSplit O).symm (i, u)) =
      replicaAtSite v ((pinSplit O).symm (j, u)) :=
    Prod.ext (funext fun e ↦ congrArg Prod.fst (he e)) (funext fun e ↦ congrArg Prod.snd (he e))
  rw [hs]

def overlap {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι) : ℂ :=
  ∑ i, f i * conj (f (σ i))

theorem field_overlap [NeZero D] (X : SiteRows G D 1) (O A : Finset V) :
    replicaContraction (fixedField X O A) = (D : ℂ)⁻¹ ^ (pinCut G O A).card *
      overlap (pinState X O) (pinPerm O A) := by
  rw [field_group]
  refine diagonal_sum _ (fun i ↦ pinState X O i * conj (pinState X O (pinPerm O A i))) ?_
  intro i j h
  have hh (e : PinEdge G O) (ht : edgeTouches O e.val) : i e = j e :=
    h e fun he ↦ (Finset.mem_filter.mp he).2.1 ht
  rw [pinState_congr X hh]
  have hp : pinState X O (pinPerm O A i) = pinState X O (pinPerm O A j) := by
    refine pinState_congr X fun e he ↦ ?_
    rw [pinPerm_apply, pinPerm_apply, hh e he]
  rw [hp]

theorem overlap_bound {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι) :
    ‖overlap f σ‖ ≤ ‖overlap f 1‖ := by
  have he : ‖overlap f 1‖ = ∑ i, ‖f i‖ ^ 2 := by
    have h : overlap f 1 = ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
      simp [overlap, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hs := Equiv.sum_comp σ (fun i ↦ ‖f i‖ ^ 2)
  have hu (i : ι) : ‖f i * conj (f (σ i))‖ ≤ (‖f i‖ ^ 2 + ‖f (σ i)‖ ^ 2) / 2 := by
    rw [norm_mul, RCLike.norm_conj]
    linarith only [sq_nonneg (‖f i‖ - ‖f (σ i)‖)]
  refine (Finset.sum_le_sum (fun i _ ↦ hu i)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
  ring

theorem field_id (X : SiteRows G D 1) (O : Finset V) :
    normalizedReplicaContraction (fixedField X O ∅) = (partialContraction X O : ℂ) ^ 2 := by
  have h : fixedField X O ∅ = fun v ↦
      replicaTensor (activityOperators X O v) (activityOperators X O v) := by
    funext v
    by_cases hv : v ∈ O
    · simp [fixedField, hv, activityOperators]
    simp only [fixedField, activityOperators, hv, ite_false, replicaTensor_one]
    ext i j
    simp [swapProfile]
  rw [h, normalizedReplicaContraction_tensor, partial_complex, sq]

theorem field_bound [NeZero D] (X : SiteRows G D 1) (O A : Finset V) :
    ‖normalizedReplicaContraction (fixedField X O A)‖ ≤
      (D : ℝ)⁻¹ ^ (pinCut G O A).card * partialContraction X O ^ 2 := by
  have hp : pinPerm O ∅ (G := G) (D := D) = 1 := by
    ext i e <;> simp [pinPerm_apply, flipAt]
  have hc : pinCut G O ∅ = ∅ := by simp [pinCut]
  have hid := congrArg (‖·‖) (field_id X O)
  rw [normalizedReplicaContraction, field_overlap, hc, Finset.card_empty, pow_zero,
    one_mul, hp, norm_div, norm_pow (↑(partialContraction X O) : ℂ), Complex.norm_real, Real.norm_of_nonneg
      (partialContraction_nonneg X O)] at hid
  rw [normalizedReplicaContraction, field_overlap, norm_div, norm_mul, norm_pow, norm_inv,
    Complex.norm_natCast, mul_div_assoc, ← hid]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (overlap_bound _ _) (norm_nonneg _)) (by positivity)

end PEPSProofs.AmplitudeFinitePowers

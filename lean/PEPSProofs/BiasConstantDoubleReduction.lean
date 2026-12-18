import PEPSProofs.BiasConstantDoubleNetwork
import PEPSProofs.BiasConstantMarkedReduction

/-! The remaining deterministic input in the exact form of
`bias:eq:markedidentity`, with a complex signed two-copy sum. -/

open TNLean.PEPS (TorusVertex torusGraph)
noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L]

theorem pinnedNorm_empty (r : ℂ) (x : nativeTorusSamples L 2 2) :
    pinnedNorm r x ∅ = 1 := by
  have h := meanBackground_empty 1 0 x
  rw [meanBackground_eq_pinned one_ne_zero] at h
  refine Eq.trans ?_ h
  unfold pinnedNorm
  refine congrArg nativeTorusSquaredNorm ?_
  funext v a b
  simp [pinnedRows]

/-- Uniqueness over ℂ proves reality at the same time as identification.
The factor two is already part of the recursive activity. -/
theorem activity_eq_complex {V : Type*} [DecidableEq V] (F : Finset V → ℝ)
    (h0 : F ∅ = 1) (v w : V) (T : Finset V → ℂ) (B : Finset V)
    (he : ∀ U ⊆ B, 2 * (gap F U v w : ℂ) =
      ∑ A ∈ U.powerset, T A * (F (U \ A) : ℂ) ^ 2) :
    (activity F v w B : ℂ) = T B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hb := Finset.mem_powerset.mpr (Finset.Subset.refl B)
    have hs := he B (Finset.Subset.refl _)
    rw [← Finset.sum_erase_add _ _ hb, Finset.sdiff_self, h0,
      Complex.ofReal_one, one_pow, mul_one] at hs
    rw [activity_eq, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, hs,
      Complex.ofReal_sum, sub_eq_iff_eq_add, add_comm (T B), add_left_inj]
    refine Finset.sum_congr rfl fun A ha ↦ ?_
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ha
    have h := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ih A h (fun U hu ↦ he U (hu.trans h.1))]

variable [Fact (1 < L)] [Fact (2 < L)]

/-- Signed two-copy sum on the induced graph, with no exterior factors. -/
def markedTerm (r : ℂ) (x : nativeTorusSamples L 2 2)
    (v w : TorusVertex L L) (B : Finset (TorusVertex L L)) : ℂ :=
  let K := insert v (insert w B)
  let H : Finset ↥K := {⟨v, by simp [K]⟩, ⟨w, by simp [K]⟩}
  doubleNetwork (supportPorts K) H r fun i ↦ x i.val

/-- Equation `bias:eq:markedidentity` after multiplying through by two.
The ordinary support B omits both holes. -/
def MarkedIdentity : Prop :=
  ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
    ∀ (r : ℂ) (x : nativeTorusSamples m 2 2)
      (U : Finset (TorusVertex m m)) (v w : TorusVertex m m), v ≠ w → v ∉ U → w ∉ U →
        2 * (gap (pinnedNorm r x) U v w : ℂ) =
          ∑ B ∈ U.powerset, markedTerm r x v w B * (pinnedNorm r x (U \ B) : ℂ) ^ 2

theorem MarkedIdentity.activity (hs : MarkedIdentity) (hm : 4 ≤ L)
    (r : ℂ) (x : nativeTorusSamples L 2 2) (B : Finset (TorusVertex L L))
    (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ B) (hw : w ∉ B) :
    (activity (pinnedNorm r x) v w B : ℂ) = markedTerm r x v w B := by
  apply activity_eq_complex _ (pinnedNorm_empty r x)
  exact fun U hu ↦ hs L hm r x U v w hvw (fun h ↦ hv (hu h)) (fun h ↦ hw (hu h))

theorem MarkedIdentity.square (hs : MarkedIdentity) : MarkedSquare := by
  intro m _ _ _ hm B v w hvw hv hw K H _ r x
  rw [hs.activity hm r x B v w hvw hv hw]
  exact doubleNetwork_sq (supportPorts K) H r (fun i ↦ x i.val)

/-- Quantitative two-copy estimate with no input identity. The square
is taken before integrating. -/
theorem markedTerm_sq_bound (r : ℂ) (hr : ‖r‖ ^ 2 ≤ 1 / 1152)
    (v w : TorusVertex L L) (hvw : v ≠ w) (B : Finset (TorusVertex L L)) :
    ‖∫ x, markedTerm r x v w B ^ 2 ∂nativeTorusLaw L 2 2‖ ≤
      wickBound PartialSpin.model.rootCost (insert v (insert w B)) := by
  let K := insert v (insert w B)
  let i : K := ⟨v, by simp [K]⟩
  let j : K := ⟨w, by simp [K]⟩
  let _ : Nontrivial ↥(K : Set (TorusVertex L L)) :=
    ⟨⟨i, j, fun he ↦ hvw (congrArg Subtype.val he)⟩⟩
  have hp := hadamardTorusSamples_measurePreserving L
  have hb := supportNetwork_bound K {i,j} hr
  let e := MeasurableEquiv.piCongrRight fun _ : TorusVertex L L ↦
    hadamardSample.toHomeomorph.toMeasurableEquiv
  rw [← MeasureTheory.MeasurePreserving.integral_comp' (f := e) hp
    (fun x ↦ markedTerm r x v w B ^ 2)]
  simp only [markedTerm, doubleNetwork_sq]
  exact hb.trans (partial_expansionBound_le K)

theorem markedTerm_sq_integrable (r : ℂ) (v w : TorusVertex L L)
    (B : Finset (TorusVertex L L)) :
    MeasureTheory.Integrable (fun x ↦ markedTerm r x v w B ^ 2) (nativeTorusLaw L 2 2) := by
  let K := insert v (insert w B)
  let H : Finset ↥K := {⟨v, by simp [K]⟩, ⟨w, by simp [K]⟩}
  let e := MeasurableEquiv.piCongrRight fun _ : TorusVertex L L ↦
    hadamardSample.toHomeomorph.toMeasurableEquiv
  have hp := hadamardTorusSamples_measurePreserving L
  apply (hp.integrable_comp_emb e.measurableEmbedding).mp
  simp only [Function.comp_def, markedTerm, doubleNetwork_sq]
  exact (rotatedSupport_measurePreserving (K : Set (TorusVertex L L))).integrable_comp_of_integrable
    (replicaNetwork_integrable (supportPorts K) H r)

/-- The Gaussian expansion and the identification of the squared
network are discharged by the two-copy identity. -/
theorem fixed_bias_of_marked_identity (hs : MarkedIdentity)
    (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_marked_square hs.square ha ht

end PEPSProofs.BiasConstant

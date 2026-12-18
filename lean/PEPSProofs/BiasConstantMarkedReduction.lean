import PEPSProofs.BiasConstantMoments
import PEPSProofs.BiasConstantReplicaIntegral
import PEPSProofs.BiasConstantRotation

/-! Reduce the probabilistic input to a deterministic identity for the
two marked layers on the actual induced torus graph. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph torusIncidentLeg torusIncidentLeg_surjective)

noncomputable section

namespace PEPSProofs.BiasConstant

open PartialSpin

variable {L : ℕ} [NeZero L]

/-- Restrict the rotated samples to the support. -/
theorem rotatedSupport_measurePreserving (K : Set (TorusVertex L L))
    [DecidablePred (· ∈ K)] [Fintype K] :
    MeasurePreserving (fun (x : nativeTorusSamples L 2 2) (v : K) ↦ hadamardSample (x v.val))
      (nativeTorusLaw L 2 2) (replicaLaw ↥K) := by
  let p (v : TorusVertex L L) := v ∈ K
  have hsplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : TorusVertex L L ↦ law ReplicaIndex) p
  rw [Subsingleton.elim (Subtype.fintype p) (inferInstanceAs (Fintype K))] at hsplit
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p ↦ law ReplicaIndex).prod
        (Measure.pi fun _ : {v // ¬p v} ↦ law ReplicaIndex)) (replicaLaw ↥K) :=
    measurePreserving_fst
  exact (hfst.comp hsplit).comp (hadamardTorusSamples_measurePreserving L)

variable [Fact (1 < L)] [Fact (2 < L)]

/-- For a leg crossing the support boundary, both endpoints project
to the interior site. The resulting diagonal has forced zero bits. -/
def portEdge (K : Finset (TorusVertex L L)) (v : K) (d : Fin 4) : Sym2 ↥K :=
  let f := fun u ↦ if h : u ∈ K then (⟨u, h⟩ : K) else v
  let e := (torusIncidentLeg v.val d).val.val
  s(f e.1, f e.2)

theorem portEdge_covers (K : Finset (TorusVertex L L)) (v w : K)
    (h : (torusGraph L L).Adj v.val w.val) : ∃ d, portEdge K v d = s(v,w) := by
  have hep := ManyBody.Edge.ofAdj_endpoints h
  have hi : (ManyBody.Edge.ofAdj h).val.1 = v.val ∨ (ManyBody.Edge.ofAdj h).val.2 = v.val :=
    hep.imp And.left And.right
  obtain ⟨d, hd⟩ := torusIncidentLeg_surjective v.val ⟨ManyBody.Edge.ofAdj h, hi⟩
  refine ⟨d, ?_⟩
  unfold portEdge
  rw [hd]
  rcases hep with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [hl, hr, Sym2.eq_swap]

def supportPorts (K : Finset (TorusVertex L L)) :
    Ports ((torusGraph L L).induce (K : Set (TorusVertex L L))) :=
  ⟨portEdge K, portEdge_covers K⟩

theorem supportNetwork_bound (K : Finset (TorusVertex L L))
    [Nontrivial ↥(K : Set (TorusVertex L L))] (H : Finset ↥K)
    {r : ℂ} (hr : ‖r‖ ^ 2 ≤ 1 / 1152) :
    ‖∫ x, replicaNetwork (supportPorts K) H r (fun v ↦ hadamardSample (x v.val))
      ∂nativeTorusLaw L 2 2‖ ≤ model.expansionBound K := by
  have hp := rotatedSupport_measurePreserving (K : Set (TorusVertex L L))
  have hb := replicaNetwork_bound (supportPorts K) H r hr
  have hi := replicaNetwork_integrable (supportPorts K) H r
  have he : (∫ x, replicaNetwork (supportPorts K) H r x ∂replicaLaw ↥(K : Set (TorusVertex L L))) =
      ∫ x, replicaNetwork (supportPorts K) H r (fun v ↦ hadamardSample (x v.val))
        ∂nativeTorusLaw L 2 2 := by
    rw [← hp.map_eq]
    exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [← he, WickModel.expansionBound]
  simpa only [show Fintype.card ↥(K : Set (TorusVertex L L)) = K.card from Fintype.card_coe K]
    using hb

/-- The remaining finite contraction identity. There is no probability
law or bound in this statement. Each marked layer spans the entire support. -/
def MarkedSquare : Prop :=
  ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
    ∀ (B : Finset (TorusVertex m m)) (v w : TorusVertex m m), v ≠ w → v ∉ B → w ∉ B →
      let K := insert v (insert w B)
      let H : Finset ↥K := {⟨v, by simp [K]⟩, ⟨w, by simp [K]⟩}
      ((torusGraph m m).induce (K : Set (TorusVertex m m))).Connected →
        ∀ (r : ℂ) (x : nativeTorusSamples m 2 2),
          (activity (pinnedNorm r x) v w B : ℂ) ^ 2 =
            replicaNetwork (supportPorts K) H r (fun i ↦ x i.val)

theorem partial_expansion_of_marked_square (hs : MarkedSquare) : model.Expansion := by
  intro m _ _ _ hm μ σ _ hκ B v w hvw hv hw K term hconn
  refine ⟨integrable_activity_sq μ σ v w B, ?_⟩
  have hμ : μ ≠ 0 := by intro h; norm_num [h] at hκ
  let i : K := ⟨v, by simp [K]⟩
  let j : K := ⟨w, by simp [K]⟩
  let : Nontrivial ↥(K : Set (TorusVertex m m)) :=
    ⟨⟨i, j, fun he ↦ hvw (congrArg Subtype.val he)⟩⟩
  let r := (σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ)
  have he (x : nativeTorusSamples m 2 2) : (term x : ℂ) =
      replicaNetwork (supportPorts K) {i,j} r (fun k ↦ hadamardSample (x k.val)) := by
    dsimp only [term]
    rw [sq_abs, Complex.ofReal_pow, meanBackground_eq_pinned hμ]
    exact hs m hm B v w hvw hv hw hconn r (fun u ↦ hadamardSample (x u))
  have hb := supportNetwork_bound (r := r) K {i,j} (hadamard_noise_sq_le hκ)
  rw [← show (fun x ↦ (term x : ℂ)) = _ from funext he,
    integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

/-- Only the deterministic marked identity and the two planar estimates
are inputs here. In particular, the Gaussian integrals are no longer inputs. -/
theorem fixed_bias_of_marked_square (hs : MarkedSquare)
    (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_partial_expansion (partial_expansion_of_marked_square hs) ha ht

end PEPSProofs.BiasConstant

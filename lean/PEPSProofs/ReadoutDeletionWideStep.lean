import PEPSProofs.ReadoutDeletionWideSupport
import PEPSProofs.ReadoutDeletionStepAverage
import PEPSProofs.ReadoutContourCountTorusTail

/-! Convert the sum over surviving resummed activities to the actual
rooted torus contour tail, while keeping the original step error. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Surviving resummed supports are connected in their induced graph. -/
theorem connected_of_mem_exteriorRootComponents {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {B S : Finset V} {v : V}
    (hS : S ∈ exteriorRootComponents G B v) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨hv, hRoot, _⟩ := (mem_exteriorRootComponents G B v S).mp hS
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨v, hv⟩, fun w ↦ ?_⟩
  have hw' : w.val ∈ replicaRootComponent G (S.erase v) v := by rw [hRoot]; exact w.property
  obtain ⟨hw, hWalk⟩ := (mem_replicaRootComponent G (S.erase v) v w.val).mp hw'
  have hEq : (↑(insert v (S.erase v)) : Set V) = ↑S := by
    rw [Finset.insert_erase hv]
  exact hWalk.map (SimpleGraph.induceHomOfLE (G := G) hEq.le).toHom

omit [Fact (2 < L)] in
private theorem exteriorRootComponents_card_ge
    {S : Finset (TorusVertex L L)} {v : TorusVertex L L} {R : ℕ}
    (hS : S ∈ exteriorRootComponents (torusGraph L L) (torusPrefixBall v R) v) :
    R + 2 ≤ S.card := by
  obtain ⟨_, hRoot, hOutside⟩ := (mem_exteriorRootComponents (torusGraph L L) (torusPrefixBall v R) v S).mp hS
  have hOutside' : ¬ replicaRootComponent (torusGraph L L) (S.erase v) v ⊆ torusPrefixBall v R := by
    rw [hRoot]
    exact hOutside
  simpa only [hRoot] using torus_rootComponent_card_ge (S.erase v) v R hOutside'

omit [Fact (2 < L)] in
/-- The contour supports dominate the surviving Markov comparison supports
with the same cardinalities and boundary counts. -/
theorem readoutExterior_sum_le_rooted_torus_sum
    (v : TorusVertex L L) (R : ℕ) (f : Finset (TorusVertex L L) → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∑ S ∈ exteriorRootComponents (torusGraph L L) (torusPrefixBall v R) v, f S ≤
      ∑ n ∈ Finset.Icc (R + 2) (Fintype.card (TorusVertex L L)), ∑ S : RootedTorusSupport v n, f S.val := by
  classical
  let U := exteriorRootComponents (torusGraph L L) (torusPrefixBall v R) v
  let t := Finset.Icc (R + 2) (Fintype.card (TorusVertex L L))
  let e : U ↪ Σ n : ℕ, RootedTorusSupport v n := by
    refine ⟨fun S ↦ ⟨S.val.card, ⟨S.val, ?_⟩⟩, ?_⟩
    · exact ⟨((mem_exteriorRootComponents _ _ _ _).mp S.property).1, rfl,
        connected_of_mem_exteriorRootComponents _ S.property⟩
    · intro S T h
      exact Subtype.ext (congrArg (fun a : Σ n : ℕ, RootedTorusSupport v n ↦ a.2.val) h)
  let w (a : Σ n : ℕ, RootedTorusSupport v n) := f a.2.val
  have he : U.attach.map e ⊆ t.sigma (fun n ↦ (Finset.univ : Finset (RootedTorusSupport v n))) := by
    intro p hp
    obtain ⟨S, -, rfl⟩ := Finset.mem_map.mp hp
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Finset.card_le_univ S.val⟩, Finset.mem_univ _⟩
    exact exteriorRootComponents_card_ge S.property
  calc
    _ = ∑ S ∈ U.attach, w (e S) := (Finset.sum_attach U f).symm
    _ = ∑ p ∈ U.attach.map e, w p := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ p ∈ t.sigma (fun n ↦ (Finset.univ : Finset (RootedTorusSupport v n))), w p :=
      Finset.sum_le_sum_of_subset_of_nonneg he fun p _ _ ↦ hf p.2.val
    _ = _ := Finset.sum_sigma _ _ _

set_option maxHeartbeats 1000000 in
/-- The large-bond one-step bound above the finite size cutoff. The sole
analytic premise is the centered four-copy single-support estimate. -/
theorem largeBond_torusStepError_of_wideSharpMoment (d : ℕ) (hd : 64 ≤ d + 1) {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1 / 2) (hDecay : 48 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * decayParameter q) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], max 4 L₀ ≤ L →
        ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
          (∀ (h : H → Fin 2) (a : Fin 2) (S : Finset (TorusVertex L L)),
            letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
            let Q := torusGraph L L
            let B := torusPrefixBall v R
            v ∈ S → (Q.induce (S : Set (TorusVertex L L))).Connected → ¬ S ⊆ B →
            (∫⁻ x, deletionSharpActivity q (history H h) B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw Q (d + 1) 2) ≤
              ENNReal.ofReal (wideSharpSpinWeight ((d + 1 : ℕ) : ℝ) q L S.card (supportBoundaryCount Q S) ^ 2)) →
          torusStepError (d + 1) q H v R ≤ C * (1 - 2 * q) * Real.exp (-decayParameter q / 8) ^ R := by
  let D := ((d + 1 : ℕ) : ℝ)
  have hD : 64 ≤ D := by
    change (64 : ℝ) ≤ ((d + 1 : ℕ) : ℝ)
    exact_mod_cast hd
  have hD4 : 4 < D := by linarith
  have hd4 : 4 < d := by omega
  have hD2 : 4 < D ^ 2 := by nlinarith
  let Hseam := readoutWideSeamCharge D
  obtain ⟨L₀, C, hC, hTail⟩ :=
    largeBond_weighted_rootedTorusSupportTail (q := q) hD hDecay (readoutWideSeamCharge_one_le hD4)
  let K := (nativePathConditionalCost (d + 1)).toReal ^ (1 / 4 : ℝ) * Real.sqrt 96
  have hK : 0 ≤ K := by positivity
  refine ⟨L₀, (K + 1) * C, by positivity, ?_⟩
  intro L _ _ _ hL H v R hv hMoment
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let Q := torusGraph L L
  let B := torusPrefixBall v R
  let U := exteriorRootComponents Q B v
  let b := fun S : Finset (TorusVertex L L) ↦ supportBoundaryCount Q S
  let f (S : Finset (TorusVertex L L)) :=
    Hseam ^ ((S.card : ℝ) / L) * readoutWideSizeCharge D q ^ S.card * wideEdgeCharge D ^ b S
  have hf (S : Finset (TorusVertex L L)) : 0 ≤ f S := by
    unfold f Hseam readoutWideSizeCharge wideEdgeCharge edgeCharge
    have hK' : 0 ≤ spinCharge D := by unfold spinCharge; positivity [show 0 < D by linarith]
    have hc : 0 ≤ cavityCharge D := zero_le_one.trans (one_le_cavityCharge_of_large hD4)
    have hc2 : 0 ≤ cavityCharge (D ^ 2) := zero_le_one.trans (one_le_cavityCharge_of_large hD2)
    unfold readoutWideSeamCharge
    positivity
  have hStep := readoutStep_integral_le_support_sum (G := Q) hq hq₁ (Nat.succ_ne_zero d) H B v hv
    (by simp [B, torusPrefixBall]) (fun S ↦ K * f S) (fun S _ ↦ mul_nonneg hK (hf S)) (by
      intro h a S hS
      obtain ⟨hvS, _, hSB⟩ := (mem_exteriorRootComponents Q B v S).mp hS
      have hConn := connected_of_mem_exteriorRootComponents Q hS
      exact torus_wide_sharpExteriorContribution_charge hq hq₁ ((le_max_left _ _).trans hL) d hd4
        (history H h) B S v a hvS (by simp [history, hv]) hConn hSB (hMoment h a S hvS hConn hSB))
  have hSmall := readoutExterior_sum_le_rooted_torus_sum v R f hf
  let sizes := Finset.Icc (R + 2) (Fintype.card (TorusVertex L L))
  have hTail' := hTail L v R sizes ((le_max_right _ _).trans hL)
    (fun n hn ↦ (show R ≤ R + 2 by omega).trans (Finset.mem_Icc.mp hn).1)
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hSum :
      (∑ n ∈ sizes, ∑ S : RootedTorusSupport v n, f S.val) ≤ C * Real.exp (-decayParameter q / 8) ^ R := by
    refine le_trans ?_ hTail'
    apply le_of_eq
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    have hEdge := congrArg (fun e : DecidableEq (TorusVertex L L) ↦
      @supportBoundaryCount (TorusVertex L L) _ e Q _ S.val) hDec
    simp only [f, b, Q, Hseam, ← hEdge, S.property.2.1, readoutWideSizeCharge]
  change torusStepError (d + 1) q H v R ≤ _
  calc
    _ ≤ (1 - 2 * q) / 2 * ∑ S ∈ U, K * f S := hStep
    _ = ((1 - 2 * q) / 2 * K) * ∑ S ∈ U, f S := by
      rw [← Finset.mul_sum]
      exact (mul_assoc _ K _).symm
    _ ≤ ((1 - 2 * q) / 2 * K) * (C * Real.exp (-decayParameter q / 8) ^ R) :=
      mul_le_mul_of_nonneg_left (hSmall.trans hSum) (mul_nonneg (by linarith) hK)
    _ ≤ _ := by
      have hk : (1 - 2 * q) / 2 * K ≤ (K + 1) * (1 - 2 * q) := by
        have hq' : 0 ≤ 1 - 2 * q := by linarith
        nlinarith [mul_nonneg hq' hK]
      convert mul_le_mul_of_nonneg_right hk (mul_nonneg hC.le (by positivity : 0 ≤ Real.exp (-decayParameter q / 8) ^ R)) using 1
      ring

end PEPSProofs.ReadoutBorn

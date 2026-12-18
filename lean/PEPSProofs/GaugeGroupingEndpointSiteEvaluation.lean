import PEPSProofs.GaugeGroupingEndpointDigitEmbedding

/-! Spectator zeros and fixed gates implement the exact native endpoint digit basis inclusion. -/

open Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

open Classical in
/-- A physical gate word evaluated at its center sites, with the spectator zero constraint. -/
noncomputable def physicalWordAtSites {S : Type*} {p d n : ℕ} [NeZero p]
    (g : Fin n → PhysicalGateTileInstruction p d) (centers : Fin n ↪ S) (σ : S → Fin p) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  if ∀ v, v ∉ Set.range centers → σ v = 0 then
    gateStripProduct n (selectedPhysicalGates g (σ ∘ centers))
  else 0

/-- The physical coefficient of an entire filtered and digit-emitting endpoint word.
Both a nonzero spectator and a nonzero fixed gate give an exact zero row. -/
theorem physicalWordAtSites_endpoint {S : Type*} [Fintype S] {p d k : ℕ} [NeZero p] [NeZero d]
    [DecidableEq (S → Fin p)] (hp : 2 ≤ p) (keep : Bool) (g : Fin k → GateTileInstruction d)
    (centers : Fin (k+(1+(Nat.clog p d+(Nat.clog p d+Nat.clog p d)))) ↪ S)
    (σ : S → Fin p) (x : Fin 3 → Fin d) :
    physicalWordAtSites (endpointPhysicalGateWord (by omega : 0 < p) keep g) centers σ 0 x =
      ((Matrix.basisInclusion (boundaryDigitsSiteEmbedding hp ((endpointGateDigitIndex k (Nat.clog p d)).trans centers)) *
        gateTileTrackMatrix false (gateTileCoordinateFilter d keep) * gateStripProduct k g)
        : Matrix (S → Fin p) (Fin 3 → Fin d) ℂ) σ x := by
  classical
  let s := Nat.clog p d
  let E := (endpointGateDigitIndex k s).trans centers
  let q := σ ∘ centers
  unfold physicalWordAtSites
  by_cases hsat : ∀ v, v ∉ Set.range centers → σ v = 0
  · rw [ite_eq_left hsat]
    by_cases hfixed : ∀ j, j ∉ Set.range (endpointGateDigitIndex k s) → q j = 0
    · have hq := endpointGateLabels_eq_of_fixed_zero q hfixed
      change gateStripProduct _ (selectedPhysicalGates (endpointPhysicalGateWord (by omega : 0 < p) keep g) q) 0 x = _
      rw [hq, gateStripProduct_endpointPhysicalGateWord hp]
      have hE (v : S) (hv : v ∉ Set.range E) : σ v = 0 := by
        by_cases he : v ∈ Set.range centers
        · obtain ⟨j,rfl⟩ := he
          apply hfixed
          rintro ⟨ej,hej⟩
          exact hv ⟨ej, congrArg centers hej⟩
        · exact hsat v he
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply congrArg (fun y ↦ y * gateStripProduct k g j x)
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [endpointDigitEmbedding_readout hp E σ hE t]
      rfl
    · push Not at hfixed
      obtain ⟨j,hj,hq⟩ := hfixed
      rw [endpointGateWord_zero_of_fixed_nonzero (by omega : 0 < p) keep g q j hj hq, Matrix.zero_apply]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero (fun a _ ↦ ?_), zero_mul]
      have hE : centers j ∉ Set.range E := by
        rintro ⟨ej,he⟩
        exact hj ⟨ej,centers.injective he⟩
      rw [endpointDigitEmbedding_zero_of_off hp E σ a (centers j) hE hq, zero_mul]
  · rw [ite_eq_right hsat, Matrix.zero_apply]
    push Not at hsat
    obtain ⟨v,hv,hσ⟩ := hsat
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun a _ ↦ ?_), zero_mul]
    have hE : v ∉ Set.range E := by
      rintro ⟨ej,he⟩
      exact hv ⟨endpointGateDigitIndex k s ej,he⟩
    rw [endpointDigitEmbedding_zero_of_off hp E σ a v hE hσ, zero_mul]

end PEPSProofs.GaugeGrouping

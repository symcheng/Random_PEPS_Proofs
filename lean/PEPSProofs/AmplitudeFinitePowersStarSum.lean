import PEPSProofs.AmplitudeFinitePowersSiteMoment
import PEPSProofs.AmplitudeFinitePowersStarClear
import PEPSProofs.AmplitudeFinitePowersDecode

/-! Sum all removed single-site stars at the exact radial cost. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {σ τ : V → WickSpin} {D : ℕ}

theorem self_bond (D : ℕ) (s : WickSpin) : wickSpinEdgeWeight D s s = 1 := by
  simp [wickSpinEdgeWeight, wickSpinDistance, wickSpinLength]

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem Cleared.edge (hc : Cleared G S σ τ) (D : ℕ) {v w : V} (h : G.Adj v w) :
    wickSpinEdgeWeight D (σ v) (σ w) = wickSpinEdgeWeight D (τ v) (τ w) *
      (wickSpinEdgeWeight D (τ v) (σ v) * wickSpinEdgeWeight D (τ w) (σ w)) := by
  by_cases hv : σ v = τ v
  · by_cases hw : σ w = τ w
    · simp only [hv, hw, self_bond, mul_one]
    · have he := ((hc w hw).2 v h.symm).2
      simp only [hv, he, self_bond, one_mul]
  obtain ⟨hw, he⟩ := (hc v hv).2 w h
  rw [hw, he, self_bond, mul_one, one_mul, wickSpinEdgeWeight, wickSpinEdgeWeight,
    wickSpinDistance_comm]

theorem Cleared.weight (hc : Cleared G S σ τ) (D : ℕ)
    (hd : ∀ v, Fintype.card (IncidentEdge G v) = 4) :
    wickGraphSpinWeight G D σ = wickGraphSpinWeight G D τ *
      ∏ v ∈ S, wickSpinEdgeWeight D (τ v) (σ v) ^ 4 := by
  let f := fun v ↦ wickSpinEdgeWeight D (τ v) (σ v)
  have hp : (∏ e : Edge G, f e.val.1 * f e.val.2) =
      ∏ v : V, ∏ _ : IncidentEdge G v, f v := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_prod, Complex.ofReal_mul] using
      (TNLean.PEPS.prod_incident_eq_prod_edge (G := G) (fun v _ ↦ (f v : ℂ))).symm
  rw [wickGraphSpinWeight, wickGraphSpinWeight]
  have he (e : Edge G) := hc.edge D e.property.2
  simp_rw [he]
  rw [Finset.prod_mul_distrib, hp]
  simp only [Finset.prod_const, Finset.card_univ, hd]
  refine congrArg (_ * ·) (Finset.prod_subset (Finset.subset_univ S) ?_).symm
  intro v _ hv
  have h : σ v = τ v := not_ne_iff.mp fun hn ↦ hv (hc v hn).1
  simp [f, h, self_bond]

theorem star_fiber (S : Finset V) (τ : V → WickSpin) (D : ℕ) :
    (∑ σ ∈ pinned S (1 : WickSpin), ∏ v ∈ S, wickSpinEdgeWeight D (τ v) (σ v) ^ 4) ≤
      siteFourth ((D : ℝ)⁻¹ ^ 4) ^ S.card := by
  let F (v : S) (s : WickSpin) := wickSpinEdgeWeight D (τ v) s ^ 4
  let f (σ : V → WickSpin) (v : S) := σ v
  have hs : (∑ ρ : S → WickSpin, ∏ v : S, F v (ρ v)) =
      siteFourth ((D : ℝ)⁻¹ ^ 4) ^ S.card := by
    rw [← Fintype.prod_sum F]
    simp [F, star_sum]
  have hi : Set.InjOn f (↑(pinned S (1 : WickSpin)) : Set (V → WickSpin)) := by
    intro σ hσ ρ hρ he
    funext v
    by_cases hv : v ∈ S
    · exact congrFun he ⟨v, hv⟩
    · exact (mem_pinned.mp hσ v hv).trans (mem_pinned.mp hρ v hv).symm
  rw [← hs]
  classical
  refine Finset.sum_le_sum_of_injOn f hi (Finset.subset_univ _) ?_
    (fun _ _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ by unfold F; positivity))
  intro σ _
  exact (Finset.prod_attach S (fun v ↦ wickSpinEdgeWeight D (τ v) (σ v) ^ 4)).symm.le

def reduced (G : SimpleGraph V) (S : Finset V) : Finset (V → WickSpin) := by
  classical
  exact (pinned S 1).filter (NoStars G S)

omit [DecidableRel G.Adj] in
theorem mem_reduced : τ ∈ reduced G S ↔ τ ∈ pinned S 1 ∧ NoStars G S τ := by
  classical
  exact Finset.mem_filter

theorem sum_clear (S : Finset V) (D : ℕ) (hd : ∀ v, Fintype.card (IncidentEdge G v) = 4) :
    (∑ σ ∈ pinned S (1 : WickSpin), wickGraphSpinWeight G D σ) ≤
      siteFourth ((D : ℝ)⁻¹ ^ 4) ^ S.card * ∑ τ ∈ reduced G S, wickGraphSpinWeight G D τ := by
  let F (σ τ : V → WickSpin) := wickGraphSpinWeight G D τ *
    ∏ v ∈ S, wickSpinEdgeWeight D (τ v) (σ v) ^ 4
  have hs (σ : V → WickSpin) (hσ : σ ∈ pinned S 1) :
      wickGraphSpinWeight G D σ ≤ ∑ τ ∈ reduced G S, F σ τ := by
    obtain ⟨τ, hc, ht⟩ := clear_exists G S σ
    have hh : τ ∈ reduced G S := mem_reduced.mpr ⟨hc.pinned hσ, ht⟩
    rw [hc.weight D hd]
    exact Finset.single_le_sum (f := F σ) (fun ρ _ ↦
      mul_nonneg (wickGraphSpinWeight_nonneg (by positivity) _)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)) hh
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  unfold F
  rw [← Finset.mul_sum, mul_comm _ (wickGraphSpinWeight G D τ)]
  exact mul_le_mul_of_nonneg_left (star_fiber _ _ _) (wickGraphSpinWeight_nonneg (by positivity) _)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem unit_fourth_reduced [NeZero D] (U : Finset TV) :
    (∫ x, unitZ U x ^ 4 ∂Domain.law L D) ≤ ∑ τ ∈ reduced TG U, wickGraphSpinWeight TG D τ := by
  have h := (partition_spin (G := TG) (D := D) U 4).trans
    (sum_clear U D (fun _ ↦ TNLean.PEPS.card_torusIncidentEdge _))
  rw [unit_fourth] at h
  exact le_of_mul_le_mul_left h (by unfold siteFourth; positivity)

end PEPSProofs.AmplitudeFinitePowers

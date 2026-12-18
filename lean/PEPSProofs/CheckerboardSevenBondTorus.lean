import PEPSProofs.CheckerboardSevenBondSeam

/-! Return to the actual binary activity on a connected torus support. The same
opened graph controls the predecessor count, the omitted edges and the fourth moment. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def whiteSite (he : 2 ∣ L) (phase : ZMod 2) (v : TV) : Bool :=
  !(checkerboardSevenBlack he phase v)

omit [Fact (2 < L)] in
theorem whiteSite_adj (he : 2 ∣ L) (phase : ZMod 2) (x y : TV) (hxy : (Γ).Adj x y) :
    whiteSite he phase y = !(whiteSite he phase x) := by
  have hh := checkerboardSevenBlack_adj he phase hxy
  unfold whiteSite
  cases hx : checkerboardSevenBlack he phase x <;>
    cases hy : checkerboardSevenBlack he phase y <;> simp [hx, hy] at hh ⊢

theorem opened_degree (S : Finset TV) (J : SimpleGraph TV) [DecidableRel J.Adj]
    (hj : J ≤ Γ) (v : TV) : supportDegree J S v ≤ 4 := by
  rw [← torus_degree_four v, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun x hx ↦ ((Γ).mem_neighborFinset v x).mpr ?_
  exact hj (Finset.mem_filter.mp hx).2

theorem torus_opening (S : Finset TV) (r : TV) (hr : r ∈ S)
    (hs : ((Γ).induce (S : Set TV)).Connected) :
    ∃ (J : SimpleGraph TV) (_ : DecidableRel J.Adj) (k : ℕ),
      J ≤ Γ ∧ RootedPeeling J r S k ∧
      2 * (wickLostInteriorEdges Γ J S).card + supportBoundaryCount Γ S = 2 * k + 4 ∧
      (wickLostInteriorEdges Γ J S).card * L ≤ 2 * S.card := by
  obtain ⟨J, dec, k, hj, ho, hk⟩ := torus_rootedDeletionPeeling S ⟨r, hr⟩ hs
  let _ : DecidableRel J.Adj := dec
  have hd (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have he := twice_wickLostInteriorEdges_add_boundary hj hd ho
  refine ⟨J, dec, k, hj, ho, he, ?_⟩
  rw [← he, Nat.add_mul, Nat.mul_assoc] at hk
  omega

def openedPrice (J : SimpleGraph TV) [DecidableRel J.Adj] (S : Finset TV) (r : TV)
    (c : TV → Bool) (k : ℕ) : ℝ :=
  16 * (37577 * (∏ x ∈ S.erase r, liftRate (c x) (supportDegree J S x)) * oneRate ^ k *
    seamMax ^ (wickLostInteriorEdges Γ J S).card)

theorem fourth_opened (H : SpinChecks) (he : 2 ∣ L) (phase : ZMod 2)
    (h : TV → Option (Fin 2)) (hw : ∀ x, whiteSite he phase x = true → h x = none)
    (B S : Finset TV) (r : TV) (hr : r ∈ S)
    {J : SimpleGraph TV} [DecidableRel J.Adj] (hj : J ≤ Γ)
    {k : ℕ} (ho : RootedPeeling J r S k) :
    fourth 7 h B S r ≤ ENNReal.ofReal (openedPrice J S r (whiteSite he phase) k) := by
  have hd (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  refine (fourth_le_kernel h B S r hr).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 16)
  exact lifted_field_sum_le H hj hd S (fun x _ ↦ opened_degree S J hj x)
    h r _ hw (whiteSite_adj he phase) ho

theorem fourth_torus_opening (H : SpinChecks) (he : 2 ∣ L) (phase : ZMod 2)
    (h : TV → Option (Fin 2)) (hw : ∀ x, whiteSite he phase x = true → h x = none)
    (B S : Finset TV) (r : TV) (hr : r ∈ S) (hs : ((Γ).induce (S : Set TV)).Connected) :
    ∃ (J : SimpleGraph TV) (_ : DecidableRel J.Adj) (k : ℕ),
      J ≤ Γ ∧ RootedPeeling J r S k ∧
      2 * (wickLostInteriorEdges Γ J S).card + supportBoundaryCount Γ S = 2 * k + 4 ∧
      (wickLostInteriorEdges Γ J S).card * L ≤ 2 * S.card ∧
      fourth 7 h B S r ≤ ENNReal.ofReal (openedPrice J S r (whiteSite he phase) k) := by
  obtain ⟨J, dec, k, hj, ho, hcount, hm⟩ := torus_opening S r hr hs
  let _ : DecidableRel J.Adj := dec
  exact ⟨J, dec, k, hj, ho, hcount, hm, fourth_opened H he phase h hw B S r hr hj ho⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven

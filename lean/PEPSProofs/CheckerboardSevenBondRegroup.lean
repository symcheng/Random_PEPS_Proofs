import PEPSProofs.CheckerboardSevenBondPhysical

/-! Sum the bond labels before taking absolute values. The four root choices
are independent of both the site masks and the marks. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Classical ENNReal

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "Lab" => Fin 4 → ReplicaLabels Γ (D ^ 2)
local notation "Directions" => Fin 4 → Fin 2
local notation "Field" => TorusVertex L L → WickEightSpin

def splitIndices (D : ℕ) (B S : Finset TV) (r : TV) :
    (Fin 4 → TermIndex D B S r) ≃
      (Fin 4 → Fin 2) × FourMasks B S r × (Fin 4 → ReplicaLabels Γ (D ^ 2)) where
  toFun u := (fun t ↦ (u t).2.1, fun t ↦ (u t).2.2, fun t ↦ (u t).1)
  invFun p t := (p.2.2 t, p.1 t, p.2.1 t)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero D] in
theorem split_sum (B S : Finset TV) (r : TV) (f : (Fin 4 → TermIndex D B S r) → ℂ) :
    ∑ u, f u = ∑ k : Directions, ∑ m : FourMasks B S r, ∑ l : Lab,
      f (fun t ↦ (l t, k t, m t)) := by
  rw [← (splitIndices D B S r).symm.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

def virtualEdges (l : Lab) (σ : Field) :=
  ∏ e : Edge Γ, edgeSpin (packEight l e) (σ e.val.1) (σ e.val.2)

def rootSign (k : Directions) : ℂ := ∏ t, if k t = 0 then 1 else -1

def selected (S : Finset TV) (r : TV) (l : Lab) := ∀ t, support S r (l t) = S

def selectedSum (D : ℕ) [NeZero D] (S : Finset TV) (r : TV) (σ : Field) :=
  ∑ l : Fin 4 → ReplicaLabels Γ (D ^ 2), if selected S r l then virtualEdges l σ else 0

theorem marks_sign (B S : Finset TV) (r : TV) (k : Directions)
    (m : FourMasks B S r) (l : Lab) :
    marks (fun t ↦ (l t, k t, m t)) =
      if selected S r l then rootSign k else 0 := by
  by_cases he : selected S r l
  · rw [ite_eq_left he]
    exact Finset.prod_congr rfl fun t _ ↦ ite_eq_left (he t)
  rw [ite_eq_right he]
  obtain ⟨t, ht⟩ := not_forall.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

theorem fixedSum_field (h : TV → Option (Fin 2)) (a : Fin 2)
    (B S : Finset TV) (r : TV) (k : Directions) (m : FourMasks B S r) (l : Lab) :
    let u := fun t ↦ (l t, k t, m t)
    fixedSum (weights h a u) (active u) (indices u) =
      ∑ π : Spins m, physical (effects h r a k) m π * virtualEdges l (spinField m π) := by
  intro u
  rfl

theorem label_sum (h : TV → Option (Fin 2)) (a : Fin 2)
    (B S : Finset TV) (r : TV) (k : Directions) (m : FourMasks B S r) :
    (∑ l : Lab, let u := fun t ↦ (l t, k t, m t)
      marks u * fixedSum (weights h a u) (active u) (indices u)) =
      rootSign k * ∑ π : Spins m,
        physical (effects h r a k) m π * selectedSum D S r (spinField m π) := by
  dsimp only
  have expand := fixedSum_field (D := D) h a B S r k m
  simp_rw [marks_sign, expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [selectedSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases he : selected S r l <;> simp only [he, ite_true, ite_false, zero_mul, mul_zero]

theorem spinMoment_fields (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2) :
    spinMoment D h B S r a = ∑ k : Directions, rootSign k *
      ∑ m : FourMasks B S r, ∑ π : Spins m,
        physical (effects h r a k) m π * selectedSum D S r (spinField m π) := by
  rw [spinMoment, split_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ label_sum h a B S r k m

theorem rootSign_norm (k : Directions) : ‖rootSign k‖ = 1 := by
  rw [rootSign, norm_prod]
  refine Finset.prod_eq_one fun t _ ↦ ?_
  split <;> simp

theorem spinMoment_le (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV)
    (hr : r ∈ S) (a : Fin 2) :
    ‖spinMoment D h B S r a‖ ≤ 16 *
      ∑ σ ∈ wickEightSupportFields S, price h r σ * ‖selectedSum D S r σ‖ := by
  let T := ∑ σ ∈ wickEightSupportFields S, price h r σ * ‖selectedSum D S r σ‖
  rw [spinMoment_fields]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Directions, T := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, rootSign_norm, one_mul]
      exact masks_price (B := B) hr h a k (selectedSum D S r)
    _ = 16 * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num

theorem fourth_le_fields (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV)
    (hr : r ∈ S) :
    fourth D h B S r ≤ ENNReal.ofReal (16 *
      ∑ σ ∈ wickEightSupportFields S, price h r σ * ‖selectedSum D S r σ‖) := by
  rw [fourth_eq_spinMoment]
  exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans (spinMoment_le h B S r hr 0))

end PEPSProofs.ReadoutBorn.CheckerboardSeven

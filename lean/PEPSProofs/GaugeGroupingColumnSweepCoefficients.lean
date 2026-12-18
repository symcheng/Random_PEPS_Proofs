import PEPSProofs.GaugeGroupingColumnSweep

/-! Coefficients of the serial operator are the literal sums over the horizontal label interfaces. -/

open Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {H V P : Type*} [Fintype H] [Fintype V] [Fintype P] [DecidableEq H] [DecidableEq V] [DecidableEq P]

private def interfaceSnocEquiv (n : ℕ) : (H × (Fin n → H)) ≃ (Fin (n+1) → H) where
  toFun p := Fin.lastCases p.1 p.2
  invFun q := (q (Fin.last n), fun j ↦ q j.castSucc)
  left_inv p := by
    apply Prod.ext
    · change Fin.lastCases p.1 p.2 (Fin.last n) = p.1
      exact Fin.lastCases_last
    · funext j
      change Fin.lastCases p.1 p.2 j.castSucc = p.2 j
      exact Fin.lastCases_castSucc j
  right_inv q := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact Fin.lastCases_last
    · exact Fin.lastCases_castSucc i

omit [Fintype H] [DecidableEq H] in
private theorem interface_left_prefix {n : ℕ} (west middle : H) (η : Fin n → H)
    (j : Fin (n+1)) :
    Fin.cases (motive := fun _ ↦ H) west (Fin.lastCases (motive := fun _ ↦ H) middle η) j.castSucc = Fin.cases (motive := fun _ ↦ H) west η j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rfl
  · change Fin.lastCases middle η i.castSucc = η i
    exact Fin.lastCases_castSucc i

omit [Fintype H] [DecidableEq H] in
private theorem interface_right_prefix {n : ℕ} (east middle : H) (η : Fin n → H)
    (j : Fin (n+1)) :
    Fin.lastCases (motive := fun _ ↦ H) east (Fin.lastCases (motive := fun _ ↦ H) middle η) j.castSucc =
      Fin.lastCases (motive := fun _ ↦ H) middle η j :=
  Fin.lastCases_castSucc j

/-- Each complete column sweep coefficient has exactly one sum over its sequence of
internal horizontal virtual configurations. -/
theorem gaugeColumnSweep_succ_apply (n : ℕ)
    (C : Fin (n+1) → Matrix (H × P) (H × V) ℂ)
    (east : H) (σ : Fin (n+1) → P) (west : H) (a : Fin (n+1) → V) :
    gaugeColumnSweep (n+1) C (east,σ) (west,a) =
      ∑ η : Fin n → H, ∏ j : Fin (n+1),
        C j (Fin.lastCases east η j, σ j) (Fin.cases west η j, a j) := by
  classical
  induction n generalizing east with
  | zero =>
    rw [gaugeColumnSweep, appendGaugeColumn_apply]
    have hzero (h : H) (g : Fin 0 → Matrix (H × P) (H × V) ℂ) (u : Fin 0 → P) (v : Fin 0 → V) :
        gaugeColumnSweep 0 g (h,u) (west,v) = if h = west then 1 else 0 := Matrix.one_apply
    simp only [hzero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Fintype.sum_unique, Fin.prod_univ_zero, Fin.prod_univ_succ, Fin.cases_zero, Fin.fin_one_eq_zero]
    have he : (0 : Fin 1) = Fin.last 0 := rfl
    rw [he, Fin.lastCases_last]
  | succ n ih =>
    rw [gaugeColumnSweep, appendGaugeColumn_apply]
    simp_rw [ih]
    rw [← (interfaceSnocEquiv (H := H) n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_castSucc]
    have he : (interfaceSnocEquiv (H := H) n) (h,η) = Fin.lastCases h η := rfl
    rw [he]
    have hLast : Fin.cases (motive := fun _ ↦ H) west (Fin.lastCases (motive := fun _ ↦ H) h η) (Fin.last (n+1)) = h := by
      change Fin.lastCases h η (Fin.last n) = h
      exact Fin.lastCases_last
    rw [Fin.lastCases_last, hLast, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [interface_left_prefix, interface_right_prefix]

end PEPSProofs.GaugeGrouping

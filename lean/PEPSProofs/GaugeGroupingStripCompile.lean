import PEPSProofs.GaugeGroupingStripSequence
import PEPSProofs.GaugeGroupingCircuit
import QICLean.Circuit.Compile.GateSubstitution
import QICLean.ManyBody.Sites.PlaceAlong

/-! QICLean's nearest-neighbor layers in the explicit tensor gate strip's coordinates. -/

open Matrix ManyBody QuantumCircuit
open scoped BigOperators Matrix Kronecker

namespace PEPSProofs.GaugeGrouping

private def gatePair (upper : Bool) : Finset (Fin 3) :=
  if upper then {1, 2} else {0, 1}

private def gatePairHigh (upper : Bool) : Fin 3 := if upper then 2 else 1
private def gatePairLow (upper : Bool) : Fin 3 := if upper then 1 else 0
private def gatePairIdle (upper : Bool) : Fin 3 := if upper then 0 else 2

private theorem gatePairHigh_mem (upper : Bool) : gatePairHigh upper ∈ gatePair upper := by
  cases upper <;> decide

private theorem gatePairLow_mem (upper : Bool) : gatePairLow upper ∈ gatePair upper := by
  cases upper <;> decide

private theorem gatePairIdle_not_mem (upper : Bool) : gatePairIdle upper ∉ gatePair upper := by
  cases upper <;> decide

private theorem gatePair_low_ne_high (upper : Bool) : gatePairLow upper ≠ gatePairHigh upper := by
  cases upper <;> decide

private theorem gatePair_mem_iff (upper : Bool) (i : Fin 3) :
    i ∈ gatePair upper ↔ i = gatePairHigh upper ∨ i = gatePairLow upper := by
  cases upper <;> fin_cases i <;> decide

private theorem gatePair_not_mem_iff (upper : Bool) (i : Fin 3) :
    i ∉ gatePair upper ↔ i = gatePairIdle upper := by
  cases upper <;> fin_cases i <;> decide

private def gatePairConfigEquiv (d : ℕ) (upper : Bool) :
    RegionConfig (Qudits (Fin 3) d) (gatePair upper) ≃ Fin d × Fin d where
  toFun x := (x ⟨gatePairHigh upper, gatePairHigh_mem upper⟩,
    x ⟨gatePairLow upper, gatePairLow_mem upper⟩)
  invFun x i := if i.val = gatePairHigh upper then x.1 else x.2
  left_inv x := by
    funext i
    have hi := (gatePair_mem_iff upper i.val).mp i.property
    rcases hi with hi | hi
    · have he : i = ⟨gatePairHigh upper, gatePairHigh_mem upper⟩ := Subtype.ext hi
      subst i
      simp only [Subtype.coe_mk, ite_true]
    · have he : i = ⟨gatePairLow upper, gatePairLow_mem upper⟩ := Subtype.ext hi
      subst i
      simp only [Subtype.coe_mk, ite_eq_right (gatePair_low_ne_high upper)]
  right_inv x := by
    exact Prod.ext (ite_eq_left rfl) (ite_eq_right (gatePair_low_ne_high upper))

private theorem gateTileTrackData_coordinates {d : ℕ} (upper : Bool) (x : Fin 3 → Fin d) :
    gateTileTrackData upper x =
      (gatePairConfigEquiv d upper (fun i ↦ x i.val), x (gatePairIdle upper)) := by
  cases upper <;> rfl

/-- The literal gate on two active rows is precisely QICLean's placed matrix. -/
theorem gateTileTrackMatrix_reindex_eq_place {d : ℕ} (upper : Bool)
    (G : Matrix (RegionConfig (Qudits (Fin 3) d) (gatePair upper))
      (RegionConfig (Qudits (Fin 3) d) (gatePair upper)) ℂ) :
    gateTileTrackMatrix upper
      (Matrix.reindex (gatePairConfigEquiv d upper) (gatePairConfigEquiv d upper) G) =
      ManyBody.place (gatePair upper) G := by
  classical
  ext y x
  rw [ManyBody.place_apply, gateTileTrackMatrix, gateTileTrackData_coordinates, gateTileTrackData_coordinates]
  have ht : (∀ v ∉ gatePair upper, y v = x v) ↔ x (gatePairIdle upper) = y (gatePairIdle upper) := by
    constructor
    · intro h
      exact (h _ (gatePairIdle_not_mem upper)).symm
    · intro h v hv
      rw [(gatePair_not_mem_iff upper v).mp hv]
      exact h.symm
  dsimp only
  by_cases h : x (gatePairIdle upper) = y (gatePairIdle upper)
  · rw [ite_eq_left h, ite_eq_left (ht.mpr h)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (ht.mp h'))]

private abbrev ThreeWireGeometry := Geometry.graph (SimpleGraph.pathGraph 3)

private theorem threeWireGeometry_cell (e : ThreeWireGeometry.Cell) :
    ∃ upper : Bool, ThreeWireGeometry.cell e = gatePair upper := by
  have hr : ∃ u v, e.val = s(u, v) :=
    e.val.inductionOn (fun u v ↦ ⟨u, v, rfl⟩)
  obtain ⟨u, v, huv⟩ := hr
  have h : (SimpleGraph.pathGraph 3).Adj u v := by
    simpa only [huv, SimpleGraph.mem_edgeSet] using e.property
  have he : e = ⟨s(u,v), h⟩ := Subtype.ext huv
  rw [he, Geometry.graph_cell_mk]
  fin_cases u <;> fin_cases v
  all_goals
    first
    | exact ⟨false, by decide⟩
    | exact ⟨true, by decide⟩
    | simp [SimpleGraph.pathGraph_adj] at h


/-- A tensor product on the two lower wires, in the common strip coordinates. -/
theorem gateTileTrackMatrix_prodOp_lower {d : ℕ}
    (u v : Matrix (Fin d) (Fin d) ℂ) :
    gateTileTrackMatrix false (u ⊗ₖ v) =
      prodOp (X := Qudits (Fin 3) d) ![v, u, 1] := by
  ext y x
  rw [prodOp_apply, Fin.prod_univ_three]
  change (if x 2 = y 2 then u (y 1) (x 1) * v (y 0) (x 0) else 0) =
    v (y 0) (x 0) * u (y 1) (x 1) * (1 : Matrix (Fin d) (Fin d) ℂ) (y 2) (x 2)
  rw [Matrix.one_apply]
  by_cases h : x 2 = y 2
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), mul_zero]

/-- A tensor product on the two upper wires, in the common strip coordinates. -/
theorem gateTileTrackMatrix_prodOp_upper {d : ℕ}
    (u v : Matrix (Fin d) (Fin d) ℂ) :
    gateTileTrackMatrix true (u ⊗ₖ v) =
      prodOp (X := Qudits (Fin 3) d) ![1, v, u] := by
  ext y x
  rw [prodOp_apply, Fin.prod_univ_three]
  change (if x 0 = y 0 then u (y 2) (x 2) * v (y 1) (x 1) else 0) =
    (1 : Matrix (Fin d) (Fin d) ℂ) (y 0) (x 0) * v (y 1) (x 1) * u (y 2) (x 2)
  rw [Matrix.one_apply]
  by_cases h : x 0 = y 0
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), zero_mul, zero_mul]

/-- The monoid of products of actual adjacent unitary gate instructions. -/
def gateTileProducts (d : ℕ) : Submonoid (Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) where
  carrier := {U | ∃ g : List (GateTileInstruction d),
    (∀ i ∈ g, i.2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) ∧
    (g.map fun i ↦ gateTileTrackMatrix i.1 i.2).prod = U}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro A B ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩
    refine ⟨g ++ f, ?_, by rw [List.map_append, List.prod_append]⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hg i) (hf i)

theorem gateTileTrackMatrix_mem_products {d : ℕ} (upper : Bool)
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    gateTileTrackMatrix upper U ∈ gateTileProducts d :=
  ⟨[(upper, U)], by simpa using hU, by simp⟩

private theorem gateTileProducts_prodOp {d : ℕ} (m : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hm : ∀ i, m i ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    prodOp (X := Qudits (Fin 3) d) m ∈ gateTileProducts d := by
  have he : prodOp (X := Qudits (Fin 3) d) m =
      gateTileTrackMatrix true (m 2 ⊗ₖ 1) * gateTileTrackMatrix false (m 1 ⊗ₖ m 0) := by
    rw [gateTileTrackMatrix_prodOp_upper, gateTileTrackMatrix_prodOp_lower, prodOp_mul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [he]
  exact mul_mem (gateTileTrackMatrix_mem_products true _ (kronecker_mem_unitary (hm 2) (one_mem _)))
    (gateTileTrackMatrix_mem_products false _ (kronecker_mem_unitary (hm 1) (hm 0)))

private theorem gateTileProducts_place {d : ℕ} (e : ThreeWireGeometry.Cell)
    (U : Matrix (RegionConfig (Qudits (Fin 3) d) (ThreeWireGeometry.cell e))
      (RegionConfig (Qudits (Fin 3) d) (ThreeWireGeometry.cell e)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    place (ThreeWireGeometry.cell e) U ∈ gateTileProducts d := by
  obtain ⟨upper, he⟩ := threeWireGeometry_cell e
  generalize ThreeWireGeometry.cell e = R at he U hU ⊢
  subst R
  rw [← gateTileTrackMatrix_reindex_eq_place]
  exact gateTileTrackMatrix_mem_products _ _ (Matrix.reindex_mem_unitaryGroup _ _ hU)


private theorem gateTileProducts_layer {d : ℕ}
    (L : Layer ThreeWireGeometry KrausGate (Qudits (Fin 3) d) (Qudits (Fin 3) d))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index) :
    L.kraus KrausGate.ev i ∈ gateTileProducts d := by
  classical
  rw [L.kraus_eq_prod_place_mul_prodOp KrausGate.ev Finset.univ.toList (Finset.nodup_toList _)
    (fun c ↦ Finset.mem_toList.mpr (Finset.mem_univ c)) i]
  refine mul_mem ((gateTileProducts d).list_prod_mem ?_)
    (gateTileProducts_prodOp _ (L.onsiteOp_mem_unitaryGroup hL i))
  intro M hM
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hM
  exact gateTileProducts_place b _ (L.ev_gate_mem_unitaryGroup hL i b)

/-- QICLean's unitary circuit on three neighboring wires admits a literal gate-strip word. -/
theorem gateTileProducts_of_isGateProduct {d k : ℕ}
    {U : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ}
    (hU : IsGateProduct ThreeWireGeometry (X := Qudits (Fin 3) d) k U) :
    U ∈ gateTileProducts d := by
  obtain ⟨⟨Ls, hLs⟩, hCost, rfl⟩ := hU
  clear hCost
  induction Ls with
  | nil => exact one_mem _
  | cons L Ls ih =>
    have hL := hLs L List.mem_cons_self
    have hLs' (L' : Layer ThreeWireGeometry KrausGate (Qudits (Fin 3) d) (Qudits (Fin 3) d))
        (hL' : L' ∈ Ls) := hLs L' (List.mem_cons_of_mem L hL')
    obtain ⟨i⟩ := L.nonempty_unique_index_of_forall_isUnitary hL
    have hc : (⟨L :: Ls, hLs⟩ : UnitaryCircuit ThreeWireGeometry (Qudits (Fin 3) d)) =
        (UnitaryCircuit.ofLayer L hL).comp ⟨Ls, hLs'⟩ := rfl
    rw [hc, UnitaryCircuit.op_comp, UnitaryCircuit.op_ofLayer L hL i.default]
    exact mul_mem (ih hLs') (gateTileProducts_layer L hL _)

/-- A strip applies its last physical tile first in the matrix product. -/
theorem gateStripProduct_eq_list {d k : ℕ} (g : Fin k → GateTileInstruction d) :
    gateStripProduct k g = ((List.ofFn g).reverse.map fun i ↦ gateTileTrackMatrix i.1 i.2).prod := by
  induction k with
  | zero => simp [gateStripProduct]
  | succ k ih =>
    rw [gateStripProduct, ih, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    rfl

private theorem gateTileTrackMatrix_identity {d : ℕ} :
    gateTileTrackMatrix false (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  rw [← Matrix.one_kronecker_one, gateTileTrackMatrix_prodOp_lower]
  convert prodOp_one (X := Qudits (Fin 3) d) using 1
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Convert the circuit word to the nonempty, temporally ordered instructions needed by the strip. -/
theorem exists_gateStripProduct_of_isGateProduct {d k : ℕ}
    {U : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ}
    (hU : IsGateProduct ThreeWireGeometry (X := Qudits (Fin 3) d) k U) :
    ∃ n, ∃ g : Fin (n + 1) → GateTileInstruction d,
      (∀ j, (g j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) ∧ gateStripProduct (n + 1) g = U := by
  obtain ⟨list, hu, hp⟩ := gateTileProducts_of_isGateProduct hU
  let q (i : Fin list.length) := list.reverse.get (Fin.cast List.length_reverse.symm i)
  let g : Fin (list.length + 1) → GateTileInstruction d := Fin.lastCases (false, 1) q
  refine ⟨list.length, g, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [show g (Fin.last list.length) = (false, 1) by simp [g]]
      exact one_mem _
    · rw [show g i.castSucc = q i by simp [g]]
      exact hu _ (List.mem_reverse.mp (List.get_mem _ _))
  · have hlist : List.ofFn q = list.reverse := by
      apply List.ext_get (by simp [q])
      intro i hq hr
      simp only [q, List.get_ofFn, Fin.cast_mk]
    rw [gateStripProduct, gateStripProduct_eq_list (fun j ↦ g j.castSucc)]
    have hfun : (fun j ↦ g j.castSucc) = q := funext fun j ↦ by simp [g]
    rw [hfun, hlist, List.reverse_reverse, hp]
    change gateTileTrackMatrix (g (Fin.last list.length)).1 (g (Fin.last list.length)).2 * U = U
    rw [show g (Fin.last list.length) = (false, 1) by simp [g],
      gateTileTrackMatrix_identity, one_mul]

end PEPSProofs.GaugeGrouping

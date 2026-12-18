import PEPSProofs.AmplitudeFinitePowersRawEnergy

/-! Two disjoint connected edge sets in the square torus, each determining a pinned spin field. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusEdgeEquiv torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Omitting one forward edge still leaves the cycle connected. -/
theorem cycle_iff (P : ZMod L → Prop) (d : ZMod L)
    (hs : ∀ z, z ≠ d → (P z ↔ P (z + 1))) (x : ZMod L) : P x ↔ P d := by
  have walk (n : ℕ) : P (d - n) ↔ P d := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases he : d - ↑(n + 1) = d
      · rw [he]
      rw [hs _ he, Nat.cast_succ, ← sub_sub, sub_add_cancel]
      exact ih
  simpa using walk (d - x).val

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem grid_iff (P : ZMod L → ZMod L → Prop)
    (row : ∀ x y, x ≠ y → (P x y ↔ P (x + 1) y))
    (link : ∀ y, P y y ↔ P y (y + 1)) (x y : ZMod L) : P x y ↔ P 0 0 := by
  have line (a b : ZMod L) := cycle_iff (fun i ↦ P i b) b (fun i ↦ row i b) a
  exact (line x y).trans (cycle_iff (fun i ↦ P i i) 0
    (fun i _ ↦ (link i).trans (line i (i + 1))) y)

/-- The horizontal family contains the diagonal vertical edges in place
of the omitted horizontal edges. The second family exchanges coordinates. -/
def horizontal (e : Edge TG) : Bool :=
  Sum.elim (fun v : TV ↦ decide (v.1 ≠ v.2)) (fun v : TV ↦ decide (v.1 = v.2))
    (torusEdgeEquiv.symm e)

def gridCut (b : Bool) (A : Finset TV) : Finset (Edge TG) :=
  (wickBoundaryEdges TG A).filter fun e ↦ horizontal e = b

variable {A B S : Finset (TorusVertex L L)} {b : Bool}

theorem cut_step (he : gridCut b A = gridCut b B) {u v : TV} (hu : (TG).Adj u v)
    (hb : horizontal (Edge.ofAdj hu) = b) :
    (u ∈ A ↔ u ∈ B) ↔ (v ∈ A ↔ v ∈ B) := by
  have h : Edge.ofAdj hu ∈ gridCut b A ↔ Edge.ofAdj hu ∈ gridCut b B := by rw [he]
  simp only [gridCut, wickBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, hb,
    and_true] at h
  rcases Edge.ofAdj_endpoints hu with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] at h <;> tauto

theorem grid_pin (he : gridCut b A = gridCut b B) (v : TV) :
    (v ∈ A ↔ v ∈ B) ↔ ((0, 0) ∈ A ↔ (0, 0) ∈ B) := by
  obtain ⟨x, y⟩ := v
  have right (i j : ZMod L) :
      horizontal (Edge.ofAdj (torusGraph_adj_right i j)) = decide (i ≠ j) := by
    change horizontal (torusEdgeEquiv (.inl (i, j))) = _
    rw [horizontal, Equiv.symm_apply_apply]
    rfl
  have up (i j : ZMod L) :
      horizontal (Edge.ofAdj (torusGraph_adj_up i j)) = decide (i = j) := by
    change horizontal (torusEdgeEquiv (.inr (i, j))) = _
    rw [horizontal, Equiv.symm_apply_apply]
    rfl
  cases b
  · refine grid_iff (fun i j ↦ (j, i) ∈ A ↔ (j, i) ∈ B) ?_ ?_ y x
    · exact fun i j hij ↦ cut_step he (torusGraph_adj_up j i) (by simp [up, hij.symm])
    · exact fun j ↦ cut_step he (torusGraph_adj_right j j) (by simp [right])
  · refine grid_iff (fun i j ↦ (i, j) ∈ A ↔ (i, j) ∈ B) ?_ ?_ x y
    · exact fun i j hij ↦ cut_step he (torusGraph_adj_right i j) (by simp [right, hij])
    · exact fun j ↦ cut_step he (torusGraph_adj_up j j) (by simp [up])

theorem gridCut_inj (b : Bool) {w : TV} (hw : w ∉ S) :
    Set.InjOn (gridCut b) (↑S.powerset : Set (Finset TV)) := by
  intro A hA B hB he
  have ha : w ∉ A := fun h ↦ hw (Finset.mem_powerset.mp hA h)
  have hb : w ∉ B := fun h ↦ hw (Finset.mem_powerset.mp hB h)
  ext v
  exact (grid_pin he v).mpr ((grid_pin he w).mp (iff_of_false ha hb))

theorem gridCut_sum (A : Finset TV) :
    (gridCut true A).card + (gridCut false A).card = supportBoundaryCount TG A := by
  rw [← card_wickBoundaryEdges]
  simpa [gridCut] using (Finset.card_filter_add_card_filter_not
    (s := wickBoundaryEdges TG A) (fun e ↦ horizontal e = true))

end PEPSProofs.AmplitudeFinitePowers

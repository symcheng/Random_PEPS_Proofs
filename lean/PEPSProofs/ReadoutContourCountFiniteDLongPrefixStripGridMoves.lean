import PEPSProofs.ReadoutContourCountFiniteDLongPrefixDP

/-! The local strip transfer enumerates exactly the available choices
at a vertex of the square-lattice scan. -/

open scoped List

namespace PEPSProofs.ReadoutBorn.Strip

/-- Already selected edges reaching this vertex, in west-south order. -/
def incomingPorts (width index : ℕ) (state : State) : List ℕ :=
  let stride := width + 1
  let west := 2 * (index - 1)
  let south := 2 * (index - stride) + 1
  (if 0 < index % stride ∧ west ∈ state.ports then [west] else []) ++
    (if 0 < index / stride ∧ south ∈ state.ports then [south] else [])

/-- Edges available to select at this vertex, in east-north order. -/
def outgoingPorts (width height index : ℕ) : List ℕ :=
  (if index % (width + 1) < width then [2 * index] else []) ++
    (if index / (width + 1) < height then [2 * index + 1] else [])

private def chooseMoves (incoming outgoing : List ℕ) : List Move :=
  match incoming with
  | [] => .blank :: (match outgoing with | [a, b] => [.beginPath a b] | _ => [])
  | [a] => outgoing.map (.extendPath a)
  | [a, b] => [.joinPaths a b]
  | _ => []

private theorem chooseMoves_eq_gridMoves (width height index : ℕ) (state : State) :
    chooseMoves (incomingPorts width index state) (outgoingPorts width height index) =
      gridMoves width height index state := by
  by_cases hW : 0 < index % (width + 1) ∧ 2 * (index - 1) ∈ state.ports <;>
    by_cases hS : 0 < index / (width + 1) ∧ 2 * (index - (width + 1)) + 1 ∈ state.ports <;>
    by_cases hE : index % (width + 1) < width <;>
    by_cases hN : index / (width + 1) < height <;>
    simp only [incomingPorts, outgoingPorts, gridMoves, chooseMoves, hW, hS, hE, hN,
      decide_true, decide_false, ite_true, ite_false, and_true, and_false,
      List.nil_append, List.append_nil, List.cons_append, List.map_nil, List.map_cons]

private theorem pair_sublist_pair (a b c d : ℕ) : [a, b] <+ [c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact List.cons.inj (h.eq_of_length rfl) |>.imp_right (fun he => (List.cons.inj he).1)
  · rintro ⟨rfl, rfl⟩
    exact List.Sublist.refl _

private theorem move_mem_chooseMoves {incoming outgoing : List ℕ} {move : Move}
    (hi : incoming.length ≤ 2) (ho : outgoing.length ≤ 2) :
    move ∈ chooseMoves incoming outgoing ↔ move.inputs = incoming ∧ move.outputs <+ outgoing := by
  match incoming with
  | [] =>
    match outgoing with
    | [] => cases move <;> simp [chooseMoves, Move.inputs, Move.outputs]
    | [a] => cases move <;> simp [chooseMoves, Move.inputs, Move.outputs]
    | [a, b] => cases move <;> simp [chooseMoves, Move.inputs, Move.outputs, pair_sublist_pair]
    | a :: b :: c :: rest => simp only [List.length_cons] at ho; omega
  | [a] =>
    cases move <;> simp [chooseMoves, Move.inputs, Move.outputs, eq_comm, and_comm]
  | [a, b] =>
    cases move with
    | blank | beginPath _ _ | extendPath _ _ => simp [chooseMoves, Move.inputs, Move.outputs]
    | joinPaths x y =>
      simp only [chooseMoves, List.mem_singleton, Move.joinPaths.injEq, Move.inputs, Move.outputs,
        List.cons.injEq, and_true, List.nil_sublist]
  | a :: b :: c :: rest => simp only [List.length_cons] at hi; omega

/-- The candidate transitions consume exactly the selected incoming
edges and choose only available outgoing edges, preserving their order. -/
theorem mem_gridMoves_iff {width height index : ℕ} {state : State} {move : Move} :
    move ∈ gridMoves width height index state ↔
      move.inputs = incomingPorts width index state ∧ move.outputs <+ outgoingPorts width height index := by
  rw [← chooseMoves_eq_gridMoves]
  apply move_mem_chooseMoves
  · unfold incomingPorts
    dsimp only
    split <;> split <;> simp
  · unfold outgoingPorts
    split <;> split <;> simp

/-- Each proposed move uses precisely zero or two of the incident legs. -/
theorem move_degree (move : Move) :
    (move.inputs ++ move.outputs).length = 0 ∨ (move.inputs ++ move.outputs).length = 2 := by
  cases move <;> simp [Move.inputs, Move.outputs]

/-- Combining the grid incidence rules and the path matching update gives
one-step conservation of the labels crossing the grid cut. -/
theorem grid_advance_conserves {width height index : ℕ} {current next : State} {move : Move}
    (hMove : move ∈ gridMoves width height index current) (h : advance current move = some next) :
    (incomingPorts width index current ++ next.ports).Perm (move.outputs ++ current.ports) ∧
      move.outputs <+ outgoingPorts width height index := by
  obtain ⟨hInputs, hOutputs⟩ := mem_gridMoves_iff.mp hMove
  exact ⟨hInputs ▸ advance_preserves_ports h, hOutputs⟩

end PEPSProofs.ReadoutBorn.Strip

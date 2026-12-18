import PEPSProofs.CheckerboardSevenBondPending

/-! Three allowed reverse moves and their paired prices at D=7. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "deg" => supportDegree Γ

/-- A reverse move from U with p pending directions to T with q.
For a dimer the white endpoint y must send outside the dimer. -/
inductive Move (black : TV → Bool) :
    Finset TV → (TV → ℕ) → Finset TV → (TV → ℕ) → CheckerboardSevenBlock → ℕ → Prop
  | dark {T : Finset TV} {p : TV → ℕ} {x : TV} {i : Fin 3}
      (hx : x ∉ T) (hb : black x = true) (hi : deg T x = i.val + 2) :
      Move black (insert x T) p T p (.inl i) (p x)
  | light {T : Finset TV} {p : TV → ℕ} {y w : TV} {j : Fin 3}
      (hy : y ∉ T) (hb : black y = false) (hj : deg T y = j.val + 2)
      (hw : w ∈ T) (hyw : (Γ).Adj y w) (hc : black w = true) :
      Move black (insert y T) p T (sendTo p w) (.inr (.inl j)) 0
  | pair {T : Finset TV} {p : TV → ℕ} {x y w : TV} {i j : Fin 3}
      (hx : x ∉ T) (hy : y ∉ T) (hxy : (Γ).Adj x y)
      (hb : black x = true) (hl : black y = false)
      (hi : deg T x = i.val + 1) (hj : deg T y = j.val + 1)
      (hw : w ∈ T) (hyw : (Γ).Adj y w) (hc : black w = true) :
      Move black (insert x (insert y T)) p T (sendTo p w) (.inr (.inr (i, j))) (p x)

variable {black : TorusVertex L L → Bool} {p : TorusVertex L L → ℕ}
  {T U : Finset (TorusVertex L L)} {x y w : TorusVertex L L}
variable {q : TorusVertex L L → ℕ} {b : CheckerboardSevenBlock} {k : ℕ}

omit [Fact (2 < L)] in
theorem deg_self (x : TV) (T : Finset TV) :
    deg (insert x T) x = deg T x := by
  rw [supportDegree, Finset.filter_insert, ite_eq_right (fun h ↦ h.ne rfl)]
  rfl

omit [Fact (2 < L)] in
theorem move_pending (hm : Move black U p T q b k) (hp : Pending black U p) :
    Pending black T q := by
  cases hm with
  | dark => exact pending_shrink hp (Finset.subset_insert _ _)
  | light hy _ _ _ hyw hc => exact pending_send hp hy hc hyw
  | pair _ hy _ _ _ _ _ _ hyw hc =>
    exact pending_send (pending_shrink hp (Finset.subset_insert _ _)) hy hc hyw

omit [Fact (2 < L)] in
theorem move_capacity (hm : Move black U p T q b k) (hp : Pending black U p) :
    k ≤ b.capacity := by
  cases hm with
  | @dark T p x i hx hb hi =>
    have h := (hp x (Finset.mem_insert_self _ _)).1
    rw [deg_self, hi] at h
    change p x ≤ 1 * (4 - (i.val + 2) - 0)
    omega
  | light => exact Nat.zero_le _
  | @pair T p x y w i j hx hy hxy hb hl hi hj hw hyw hc =>
    have h := (hp x (Finset.mem_insert_self _ _)).1
    rw [deg_self, deg_add hy, ite_eq_left hxy.symm, hi] at h
    change p x ≤ 1 * (4 - (i.val + 1) - 1)
    omega

omit [Fact (2 < L)] in
theorem move_charge (hm : Move black U p T q b k) (hp : Pending black U p) :
    (operationCharge b k : ℝ) + potential black T q ≤ potential black U p := by
  unfold operationCharge
  push_cast
  cases hm with
  | dark hx hb hi =>
    rw [potential_add _ _ hx, hi, hb]
    simp [siteCharge, CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.whiteCount,
      CheckerboardSevenBlock.earlierEdges, CheckerboardSevenBlock.internalEdge,
      CheckerboardSevenBlock.firstEarlier]
    linarith
  | @light T p y w j hy hb hj hw hyw hc =>
    have he := (hp y (Finset.mem_insert_self _ _)).2 hb
    rw [potential_send _ _ hw, potential_add _ _ hy, hj, hb, he]
    simp [siteCharge, CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.whiteCount,
      CheckerboardSevenBlock.earlierEdges, CheckerboardSevenBlock.internalEdge,
      CheckerboardSevenBlock.firstEarlier]
    linarith
  | @pair T p x y w i j hx hy hxy hb hl hi hj hw hyw hc =>
    have he := (hp y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2 hl
    have hn : x ∉ insert y T := by simp only [Finset.mem_insert, hxy.ne, hx, or_self, not_false_eq_true]
    rw [potential_send _ _ hw, potential_add _ _ hn, potential_add _ _ hy, deg_add hy,
      ite_eq_left hxy.symm, hi, hj, hb, hl, he]
    simp [siteCharge, CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.whiteCount,
      CheckerboardSevenBlock.earlierEdges, CheckerboardSevenBlock.internalEdge,
      CheckerboardSevenBlock.firstEarlier, CheckerboardSevenBlock.whiteEarlier]
    linarith

theorem dimer_index (hy : y ∉ T) (hxy : (Γ).Adj x y)
    (hw : w ∈ T) (hxw : (Γ).Adj x w) :
    ∃ i : Fin 3, deg T x = i.val + 1 := by
  have h := opened_degree (insert y T) Γ le_rfl x
  rw [deg_add hy, ite_eq_left hxy.symm] at h
  have hk : 0 < deg T x := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hxw⟩⟩
  exact ⟨⟨deg T x - 1, by omega⟩, by simp only; omega⟩

theorem oriented_pair (p : TV → ℕ) {a : TV}
    (hcolor : ∀ u v, (Γ).Adj u v → black u ≠ black v)
    (hx : x ∉ T) (hy : y ∉ T) (hxy : (Γ).Adj x y) (hb : black x = true)
    (ha : a ∈ T) (hxa : (Γ).Adj x a) (hw : w ∈ T) (hyw : (Γ).Adj y w) :
    ∃ q b k, Move black (insert x (insert y T)) p T q b k := by
  have hl : black y = false := by simpa [hb] using hcolor x y hxy
  have hc : black w = true := by simpa [hl] using hcolor y w hyw
  obtain ⟨i, hi⟩ := dimer_index hy hxy ha hxa
  obtain ⟨j, hj⟩ := dimer_index hx hxy.symm hw hyw
  exact ⟨_, _, _, .pair hx hy hxy hb hl hi hj hw hyw hc⟩

theorem move_exists (p : TV → ℕ) (hc : ∀ u v, (Γ).Adj u v → black u ≠ black v)
    (hd : Disjoint T U) (hu : CheckerboardSevenAddedBlock T U) :
    T ∪ U = T ∨ ∃ q b k, Move black (T ∪ U) p T q b k := by
  cases hu with
  | none => exact Or.inl (Finset.union_empty _)
  | @singleton x a b ha hb hne hxa hxb =>
    have hx : x ∉ T := fun h ↦ Finset.disjoint_left.mp hd h (Finset.mem_singleton_self x)
    have hn : 1 < deg T x := Finset.one_lt_card.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hxa⟩, b, Finset.mem_filter.mpr ⟨hb, hxb⟩, hne⟩
    have h4 := opened_degree T Γ le_rfl x
    let i : Fin 3 := ⟨deg T x - 2, by omega⟩
    have hi : deg T x = i.val + 2 := by simp only [i]; omega
    right
    rw [Finset.union_singleton]
    cases h : black x with
    | true => exact ⟨_, _, _, .dark hx h hi⟩
    | false => exact ⟨_, _, _, .light hx h hi ha hxa (by simpa [h] using hc x a hxa)⟩
  | @dimer x y hxy a b ha hb hxa hyb =>
    have hx : x ∉ T := fun h ↦ Finset.disjoint_left.mp hd h (by simp)
    have hy : y ∉ T := fun h ↦ Finset.disjoint_left.mp hd h (by simp)
    right
    rw [Finset.union_insert, Finset.union_singleton]
    cases h : black x with
    | true => exact oriented_pair p hc hx hy hxy h ha hxa hb hyb
    | false =>
      rw [Finset.insert_comm]
      exact oriented_pair p hc hy hx hxy.symm (by simpa [h] using hc x y hxy) hb hyb ha hxa

end PEPSProofs.ReadoutBorn.CheckerboardSeven

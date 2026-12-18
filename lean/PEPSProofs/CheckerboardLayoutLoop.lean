import PEPSProofs.CheckerboardLayoutOrders

/-! Read the nested list loops of the white generation evaluator on a successful run. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

local notation "Pt" => ℤ × ℤ

theorem cbForest_rows {α β : Type*} (P : α → β → Prop)
    (step : α → List β → Option (ForInStep (List β))) (xs : List α)
    (hs : ∀ x ∈ xs, ∀ rows out, step x rows = some out →
      ∃ row, out = .yield (row :: rows) ∧ P x row)
    (before : List α) (rows out : List β) (hb : List.Forall₂ P before rows.reverse)
    (h : forIn xs rows step = some out) :
    List.Forall₂ P (before ++ xs) out.reverse := by
  induction xs generalizing before rows with
  | nil =>
    have he : rows = out := Option.some.inj h
    simpa only [List.append_nil, ← he] using hb
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, rfl, hp⟩ := hs x (by simp) rows next hn
    have hb' : List.Forall₂ P (before ++ [x]) (row :: rows).reverse := by
      rw [List.reverse_cons]
      exact List.rel_append hb (.cons hp .nil)
    have h' := ih (fun y hy ↦ hs y (List.mem_cons_of_mem _ hy))
      (before ++ [x]) (row :: rows) hb' ht
    simpa using h'

/-- Name the actual outer loop body by unification with the certificate.
The equality in the subtype keeps the link to the executable definition. -/
def cbForestLoop (arms : List Pt) (outer : List Layout.Site) (empty : Bool) :
    { step : List Pt → List Layout.Branch → Option (ForInStep (List Layout.Branch)) //
      Layout.runForest arms outer empty = (do
        let rs ← forIn arms.sublists [] step
        pure (rs, cbTableBlack arms * cbTableOld outer)) } := by
  exact ⟨_, rfl⟩

theorem cbForest_success (arms : List Pt) (outer : List Layout.Site) (empty : Bool)
    (data : List Layout.Branch × ℚ) (h : Layout.runForest arms outer empty = some data)
    (P : List Pt → Layout.Branch → Prop)
    (hs : ∀ order ∈ arms.sublists, ∀ rows out,
      (cbForestLoop arms outer empty).val order rows = some out →
        ∃ row, out = .yield (row :: rows) ∧ P order row) :
    List.Forall₂ P arms.sublists data.1.reverse := by
  rw [(cbForestLoop arms outer empty).property] at h
  obtain ⟨rows, hr, hdata⟩ := Option.bind_eq_some_iff.mp h
  have he : (rows, cbTableBlack arms * cbTableOld outer) = data := Option.some.inj hdata
  rw [← he]
  exact cbForest_rows P _ arms.sublists hs [] [] rows .nil hr

abbrev cbOrderState := List Pt × ℚ × List ℕ
abbrev cbOrderStep := Pt → cbOrderState → Option (ForInStep cbOrderState)
abbrev cbOrderFinish := cbOrderState → Option (ForInStep (List Layout.Branch))

def cbOrderLoop (arms : List Pt) (outer : List Layout.Site) (empty : Bool)
    (order : List Pt) (rows : List Layout.Branch) :
    { pair : cbOrderStep × cbOrderFinish //
      (cbForestLoop arms outer empty).val order rows =
        (forIn order ([], 1, []) pair.1 : Option cbOrderState).bind pair.2 } := by
  exact ⟨(_, _), rfl⟩

def cbOrderStepAt (outer : List Layout.Site) (empty : Bool) (order : List Pt) : cbOrderStep :=
  (cbOrderLoop [] outer empty order []).val.1

def cbOrderFinishAt (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (rows : List Layout.Branch) : cbOrderFinish :=
  (cbOrderLoop [] outer empty order rows).val.2

theorem cbOrder_split (arms : List Pt) (outer : List Layout.Site) (empty : Bool)
    (order : List Pt) (rows : List Layout.Branch) (next : ForInStep (List Layout.Branch))
    (h : (cbForestLoop arms outer empty).val order rows = some next) :
    ∃ state, forIn order ([], 1, []) (cbOrderStepAt outer empty order) = some state ∧
      cbOrderFinishAt outer empty order rows state = some next := by
  rw [(cbOrderLoop arms outer empty order rows).property] at h
  exact Option.bind_eq_some_iff.mp h

def cbPre (outer : List Layout.Site) (b : Pt) : ℕ :=
  (outer.filter fun v ↦ Layout.state v == 2 && (Layout.incident v).contains b).length

def cbChildren (outer : List Layout.Site) (b : Pt) :=
  (cbTableActive outer).filter fun v ↦ (Layout.incident v).contains b

abbrev cbExitStep := List Layout.Site → ℚ × ℚ → Option (ForInStep (ℚ × ℚ))

def cbEmit (outer : List Layout.Site) (b : Pt) (prior : List Pt) (base : ℚ)
    (emissions : List ℕ) (s : ℚ) : Option (ForInStep cbOrderState) :=
  some (.yield (b :: prior, base * Layout.black (cbPre outer b), Layout.ceil s :: emissions))

def cbRemaining (outer : List Layout.Site) (order prior : List Pt) : ℚ :=
  ((order.drop (prior.length + 1)).map fun v ↦ beta true 1 (cbPre outer v)).prod

def cbLayerCharge (outer : List Layout.Site) (order : List Pt) (b : Pt)
    (prior : List Pt) (base : ℚ) (z : ℚ × ℚ) : ℚ :=
  base * cbRemaining outer order prior * (Layout.rates true 1 (cbPre outer b)).2 * min z.1 z.2

def cbOrderLayer (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (b : Pt) (prior : List Pt) (base : ℚ) (emissions : List ℕ) :
    { step : cbExitStep //
      cbOrderStepAt outer empty order b (prior, base, emissions) =
        if cbPre outer b < 3 then do
          let z ← forIn (cbChildren outer b).sublists (0, 0) step
          cbEmit outer b prior base emissions (cbLayerCharge outer order b prior base z)
        else cbEmit outer b prior base emissions 0 } := by
  exact ⟨_, rfl⟩

def cbExits (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (b : Pt) (prior : List Pt) : cbExitStep :=
  (cbOrderLayer outer empty order b prior 1 []).val

def cbLayerValue (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (b : Pt) (prior : List Pt) (base : ℚ) : Option ℚ :=
  if cbPre outer b < 3 then do
    let z ← forIn (cbChildren outer b).sublists (0, 0) (cbExits outer empty order b prior)
    return cbLayerCharge outer order b prior base z
  else some 0

theorem cbLayer_step (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (b : Pt) (prior : List Pt) (base : ℚ) (emissions : List ℕ) (next : ForInStep cbOrderState)
    (h : cbOrderStepAt outer empty order b (prior, base, emissions) = some next) :
    ∃ s, cbLayerValue outer empty order b prior base = some s ∧
      next = .yield (b :: prior, base * Layout.black (cbPre outer b), Layout.ceil s :: emissions) := by
  rw [(cbOrderLayer outer empty order b prior base emissions).property] at h
  unfold cbLayerValue
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨z, hz, rfl⟩, (Option.some.inj he).symm⟩
  · rename_i hc
    exact ⟨0, ite_eq_right hc, (Option.some.inj h).symm⟩

def cbBase (outer : List Layout.Site) (xs : List Pt) : ℚ :=
  (xs.map fun b ↦ Layout.black (cbPre outer b)).prod

/-- Record a successful charge for each arm, in processing order. -/
inductive cbWalk (outer : List Layout.Site) (empty : Bool) (order : List Pt) :
    List Pt → List Pt → List ℚ → Prop where
  | nil (prev : List Pt) : cbWalk outer empty order prev [] []
  | cons {prev tail : List Pt} {b : Pt} {s : ℚ} {ss : List ℚ}
      (value : cbLayerValue outer empty order b prev.reverse (cbBase outer prev) = some s)
      (rest : cbWalk outer empty order (prev ++ [b]) tail ss) :
      cbWalk outer empty order prev (b :: tail) (s :: ss)

theorem cbOrder_walk (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (prev todo : List Pt) (emissions : List ℕ) (state : cbOrderState)
    (h : forIn todo (prev.reverse, cbBase outer prev, emissions)
      (cbOrderStepAt outer empty order) = some state) :
    ∃ ss, cbWalk outer empty order prev todo ss ∧
      state = ((prev ++ todo).reverse, cbBase outer (prev ++ todo),
        (ss.map Layout.ceil).reverse ++ emissions) := by
  induction todo generalizing prev emissions with
  | nil =>
    refine ⟨[], .nil _, ?_⟩
    simpa using (show (prev.reverse, cbBase outer prev, emissions) = state
      from Option.some.inj h).symm
  | cons b tail ih =>
    rw [List.forIn_cons] at h
    obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, rfl⟩ := cbLayer_step _ _ _ _ _ _ _ _ hn
    have hb : cbBase outer (prev ++ [b]) = cbBase outer prev * Layout.black (cbPre outer b) := by
      simp [cbBase]
    have hr := ih (prev ++ [b]) (Layout.ceil s :: emissions)
    rw [List.reverse_append, List.reverse_singleton, hb] at hr
    obtain ⟨ss, hw, he⟩ := hr ht
    refine ⟨s :: ss, .cons hs hw, ?_⟩
    simpa using he

theorem cbWalk_length {outer : List Layout.Site} {empty : Bool} {order prev todo : List Pt}
    {ss : List ℚ} (h : cbWalk outer empty order prev todo ss) : ss.length = todo.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem cbWalk_get {outer : List Layout.Site} {empty : Bool} {order prev todo : List Pt}
    {ss : List ℚ} (h : cbWalk outer empty order prev todo ss) (i : ℕ) (hi : i < todo.length) :
    cbLayerValue outer empty order todo[i] (prev ++ todo.take i).reverse
      (cbBase outer (prev ++ todo.take i)) = some (ss.get ⟨i, (cbWalk_length h).symm ▸ hi⟩) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons prev tail b s ss hv _ ih =>
    cases i with
    | zero => simpa using hv
    | succ i => simpa using ih i (by simpa using hi)

end PEPSProofs.ReadoutBorn

import PEPSProofs.CheckerboardLayoutLoop

/-! The evaluator’s matrix correction and the exact contents of a successful row. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

local notation "Pt" => ℤ × ℤ

def cbOmitted (outer : List Layout.Site) (prev : List Pt) : ℚ :=
  Layout.weight ((cbTableActive outer).map fun v ↦ Layout.hits v prev).sum 0

def cbLower (choice : List Layout.Site) (prev : List Pt) : ℚ :=
  (choice.map fun v ↦ endpointWeight false 1 (Layout.old v + Layout.hits v prev)).prod

def cbFresh (outer : List Layout.Site) (b : Pt) (prev : List Pt) : ℚ :=
  let children := cbChildren outer b
  ((children.sublists.filter fun choice ↦ !choice.isEmpty).map fun choice ↦
    Layout.weight children.length choice.length * cbLower choice prev).sum

def cbExtra (outer : List Layout.Site) (b : Pt) : ℚ :=
  Layout.centered true 1 (cbPre outer b) - Layout.black (cbPre outer b)

def cbFullMatrix (outer : List Layout.Site) (order : List Pt) : ℚ :=
  cbBase outer order * ((cbTableActive outer).map fun v ↦ Layout.matrixFactorAt v order).prod

def cbTrimMatrix (outer : List Layout.Site) (order : List Pt) : ℚ :=
  cbFullMatrix outer order - cbBase outer order * cbOmitted outer order

def cbCorrection (outer : List Layout.Site) (order : List Pt) (b : Pt) : ℚ :=
  cbBase outer order / Layout.black (cbPre outer b) * cbExtra outer b *
    cbOmitted outer order.dropLast * cbFresh outer b order.dropLast

def cbLayoutMatrixRaw (outer : List Layout.Site) (empty : Bool) (order : List Pt) : ℚ :=
  if empty then
    match order.getLast? with
    | some b => if cbPre outer b < 3 then cbTrimMatrix outer order + cbCorrection outer order b
                else cbTrimMatrix outer order
    | none => cbTrimMatrix outer order
  else cbFullMatrix outer order

def cbWrite (order : List Pt) (emissions : List ℕ) (rows : List Layout.Branch)
    (m : ℚ) : Option (ForInStep (List Layout.Branch)) :=
  if m < 0 then none else some (.yield (Layout.branch order.length (Layout.ceil m) emissions :: rows))

theorem cbWrite_ok (order : List Pt) (emissions : List ℕ) (rows : List Layout.Branch)
    (m : ℚ) (next : ForInStep (List Layout.Branch)) (h : cbWrite order emissions rows m = some next) :
    next = .yield (Layout.branch order.length (Layout.ceil m) emissions :: rows) := by
  unfold cbWrite at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

theorem cbFinish_eq (outer : List Layout.Site) (empty : Bool) (order prior : List Pt)
    (emissions : List ℕ) (rows : List Layout.Branch) :
    cbOrderFinishAt outer empty order rows (prior, cbBase outer order, emissions) =
      if empty then
        match order.getLast? with
        | some b =>
          if cbPre outer b < 3 then
            if cbExtra outer b < 0 then none
            else cbWrite order emissions rows (cbTrimMatrix outer order + cbCorrection outer order b)
          else cbWrite order emissions rows (cbTrimMatrix outer order)
        | none => cbWrite order emissions rows (cbTrimMatrix outer order)
      else cbWrite order emissions rows (cbFullMatrix outer order) := by
  cases empty with
  | false => rfl
  | true =>
    dsimp only [cbOrderFinishAt, cbOrderLoop, cbForestLoop, ↓reduceIte]
    cases h : order.getLast? <;> rfl

theorem cbFinish_ok (outer : List Layout.Site) (empty : Bool) (order prior : List Pt)
    (emissions : List ℕ) (rows : List Layout.Branch) (next : ForInStep (List Layout.Branch))
    (h : cbOrderFinishAt outer empty order rows (prior, cbBase outer order, emissions) = some next) :
    next = .yield (Layout.branch order.length (Layout.ceil (cbLayoutMatrixRaw outer empty order))
      emissions :: rows) := by
  rw [cbFinish_eq] at h
  apply cbWrite_ok
  unfold cbLayoutMatrixRaw
  split at h
  · rename_i he
    rw [ite_eq_left he]
    cases hl : order.getLast? with
    | none => simpa only [hl] using h
    | some b =>
      simp only [hl] at h
      dsimp only
      split at h
      · rename_i hc
        split at h
        · contradiction
        · simpa only [ite_eq_left hc] using h
      · rename_i hc
        simpa only [ite_eq_right hc] using h
  · rename_i he
    rwa [ite_eq_right he]

def cbRecordedRow (outer : List Layout.Site) (empty : Bool) (order : List Pt)
    (ss : List ℚ) : Layout.Branch :=
  Layout.branch order.length (Layout.ceil (cbLayoutMatrixRaw outer empty order))
    (ss.map Layout.ceil).reverse

/-- Recover each row together with all its unrounded layer charges. -/
theorem cbForest_recorded (arms : List Pt) (outer : List Layout.Site) (empty : Bool)
    (data : List Layout.Branch × ℚ) (hr : Layout.runForest arms outer empty = some data) :
    List.Forall₂ (fun order row ↦ ∃ ss, cbWalk outer empty order [] order ss ∧
      row = cbRecordedRow outer empty order ss) arms.sublists data.1.reverse := by
  apply cbForest_success arms outer empty data hr
  intro order _ rows next h
  obtain ⟨state, hloop, hfinish⟩ := cbOrder_split _ _ _ _ _ _ h
  have hbase : cbBase outer [] = 1 := by simp [cbBase]
  have hw := cbOrder_walk outer empty order [] order [] state
  simp only [hbase, List.reverse_nil, List.nil_append, List.append_nil] at hw
  obtain ⟨ss, hss, rfl⟩ := hw hloop
  exact ⟨_, cbFinish_ok _ _ _ _ _ _ _ hfinish, ss, hss, rfl⟩

theorem cbSignals_perm (ss : List ℚ) (k : ℕ) (hlen : ss.length = k) :
    (ss.map Layout.ceil).reverse.Perm
      (List.ofFn fun j : Fin k ↦ Layout.ceil (ss.get (j.cast hlen.symm))) := by
  subst k
  change _root_.List.Perm _ (List.ofFn (Layout.ceil ∘ ss.get))
  rw [← List.map_ofFn, List.ofFn_get]
  exact List.reverse_perm _

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


omit [Fact (2 < L)] in
theorem cbRecorded_raw (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (outer : List Layout.Site) (empty : Bool)
    (order : List Pt) (ss : List ℚ) (far : ℚ) (hw : cbWalk outer empty order [] order ss)
    (hlen : order.length = J.val.card)
    (hm : cbArmLocalMatrix c black x J pick ≤ (cbLayoutMatrixRaw outer empty order : ℝ))
    (hs : ∀ (j : Fin J.val.card) (hj : j.val < order.length) (s : ℚ),
      cbLayerValue outer empty order order[j.val] (order.take j.val).reverse
        (cbBase outer (order.take j.val)) = some s →
        cbArmLocalLayer c black x J pick j ≤ (s : ℝ) * far) :
    cbTableRaw c black x J pick (cbRecordedRow outer empty order ss) far := by
  have he := (cbWalk_length hw).trans hlen
  refine ⟨hlen, _, _, hm, rfl, cbSignals_perm ss _ he, ?_⟩
  intro j
  have hj : j.val < order.length := hlen.symm ▸ j.isLt
  apply hs j hj
  exact cbWalk_get hw j.val hj

end PEPSProofs.ReadoutBorn

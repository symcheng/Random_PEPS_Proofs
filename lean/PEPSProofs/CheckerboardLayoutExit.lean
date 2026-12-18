import PEPSProofs.CheckerboardLayoutMatrix

/-! The two sums accumulated by every successful scalar exit. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

local notation "Pt" => ℤ × ℤ

def cbPlaced (outer : List Layout.Site) (prior : List Pt) (zs : List Layout.Site) : ℚ :=
  ((cbTableActive outer).map fun v ↦ cbSiteScalar v prior (zs.contains v)).prod

def cbIdle (outer : List Layout.Site) (prior : List Pt) : ℚ :=
  ((cbTableActive outer).map fun v ↦ Layout.scalarFactorAt v prior).prod

def cbSeed (b : Pt) (zs : List Layout.Site) : ℚ :=
  Layout.sourcePrice false b (zs.map Layout.spot)

def cbSkip (empty : Bool) (order prior : List Pt) : Bool :=
  empty && (order.drop (prior.length + 1)).isEmpty

def cbActual (outer : List Layout.Site) (prior : List Pt) (skip : Bool)
    (zs : List Layout.Site) : ℚ :=
  if skip then cbPlaced outer prior zs - cbOmitted outer prior * cbLower zs prior
  else cbPlaced outer prior zs

def cbStars (outer : List Layout.Site) (b : Pt) (prior : List Pt) (skip : Bool)
    (zs : List Layout.Site) : ℚ :=
  if skip then cbSeed b zs * cbIdle outer prior - cbOmitted outer prior * cbSeed b zs
  else cbSeed b zs * cbIdle outer prior

def cbAccumulate (w a s : ℚ) (z : ℚ × ℚ) : Option (ForInStep (ℚ × ℚ)) :=
  if a < 0 || s < 0 then none else some (.yield (z.1 + w * a, z.2 + w * s))

theorem cbExit_eq (outer : List Layout.Site) (empty : Bool) (order : List Pt) (b : Pt)
    (prior : List Pt) (zs : List Layout.Site) (z : ℚ × ℚ) :
    let w := Layout.weight (cbChildren outer b).length zs.length
    cbExits outer empty order b prior zs z =
      if !zs.isEmpty then
        if cbSkip empty order prior then
          cbAccumulate w (cbActual outer prior true zs) (cbStars outer b prior true zs) z
        else cbAccumulate w (cbActual outer prior false zs) (cbStars outer b prior false zs) z
      else some (.yield z) := by
  rfl

theorem cbExit_sums (outer : List Layout.Site) (empty : Bool) (order : List Pt) (b : Pt)
    (prior : List Pt) (xs : List (List Layout.Site)) (z out : ℚ × ℚ)
    (h : forIn xs z (cbExits outer empty order b prior) = some out) :
    let skip := cbSkip empty order prior
    let total (f : List Layout.Site → ℚ) := ((xs.filter fun zs ↦ !zs.isEmpty).map fun zs ↦
      Layout.weight (cbChildren outer b).length zs.length * f zs).sum
    out = (z.1 + total (cbActual outer prior skip), z.2 + total (cbStars outer b prior skip)) := by
  dsimp only
  induction xs generalizing z with
  | nil =>
    have he : z = out := Option.some.inj h
    simp [he]
  | cons zs xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp h
    rw [cbExit_eq] at hn
    cases hz : zs.isEmpty with
    | true =>
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      subst next
      simpa [hz] using ih z ht
    | false =>
      cases he : cbSkip empty order prior <;>
        simp only [hz, Bool.not_false, he, Bool.false_eq_true, ↓reduceIte, cbAccumulate] at hn <;>
        split at hn
      all_goals try contradiction
      all_goals
        obtain rfl := (Option.some.inj hn).symm
        rw [ih _ ht]
        simp [hz, he, add_assoc]

def cbExitPair (outer : List Layout.Site) (empty : Bool) (order : List Pt) (b : Pt)
    (prior : List Pt) : ℚ × ℚ :=
  let skip := cbSkip empty order prior
  (cbChildWeighted (cbChildren outer b) (cbActual outer prior skip),
    cbChildWeighted (cbChildren outer b) (cbStars outer b prior skip))

theorem cbLayer_value (outer : List Layout.Site) (empty : Bool) (order : List Pt) (b : Pt)
    (prior : List Pt) (base s : ℚ) (h : cbLayerValue outer empty order b prior base = some s) :
    s = if cbPre outer b < 3 then
        cbLayerCharge outer order b prior base (cbExitPair outer empty order b prior)
      else 0 := by
  unfold cbLayerValue at h
  split at h
  · rename_i ht
    rw [ite_eq_left ht]
    obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp h
    have hs := cbExit_sums _ _ _ _ _ _ _ _ hz
    simp only [zero_add] at hs
    have heq : z = cbExitPair outer empty order b prior := hs
    rw [← heq]
    exact (Option.some.inj he).symm
  · rename_i ht
    rw [ite_eq_right ht]
    exact (Option.some.inj h).symm

end PEPSProofs.ReadoutBorn

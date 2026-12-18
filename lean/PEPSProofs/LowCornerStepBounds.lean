import PEPSProofs.LowCornerTypes
import PEPSProofs.FrontierInduction

/-! Analytic hypotheses for normalized low-dimensional deletion, equation
`fd:eq:lowdelete`. The initial product is over distinct surviving endpoints. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open UniformFrontier (haar)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def branch (D p : ℕ) (c : Cut G) (x : V) (keep : Bool) (E : Cut G → ℝ) : ℝ :=
  ∑ J ∈ (c.freshNeighbors x).powerset,
    (mass D p ((c.profile x).1 + (c.profile x).2) J.card : ℝ) * E (c.child x J keep)

/-- Contact is required only two or more edges away from the change.
For the detached case the weaker estimate without the purity gain suffices. -/
structure LocalBounds (D p : ℕ) (w : V) (E : Cut G → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ E c
  initial : ∀ c, E c ≤ 4 * ∏ y ∈ c.selected.image Prod.fst,
    (haar D p (c.profile y).1 (c.profile y).2 : ℝ)
  empty : ∀ c, c.selected = ∅ → E c ≤ 0
  contact : ∀ (c : Cut G) (x : V), c.Far w 2 → 0 < (c.profile x).1 →
    (c.freshNeighbors x).Nonempty →
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (p : ℝ) * (D : ℝ) ^ (o + t)
    let f := (haar D p o t : ℝ)
    let A := f * (1 - 1 / k ^ 2)
    let B := f * (1 + 2 / k) / k
    let h := ∏ y ∈ c.spectatorSites x, (haar D p (c.profile y).1 (c.profile y).2 : ℝ)
    let V' := branch D p c x true E
    let U := branch D p c x false E
    E c ≤ A * V' + B * h * U + 7 * A / (3 * k) * Real.sqrt (V' * h * U)
  detached : ∀ (c : Cut G) (x : V), c.Far w 2 → 0 < (c.profile x).1 →
    c.freshNeighbors x = ∅ →
    E c ≤ (haar D p (c.profile x).1 (c.profile x).2 : ℝ) * E (c.child x ∅ true)

end PEPSProofs.LowCorner

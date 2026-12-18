import PEPSProofs.CheckerboardDetachedStep
import PEPSProofs.CheckerboardScaledHaar

/-! Starting and isolated cuts under the original Born-weighted Gaussian
law (main.tex 10076–10098 and 10125–10129). The graph need not be a torus.
The history may be a proper subset of the selected colour. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open FrontierHaar (boundaryFactor)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} [NeZero D]

theorem plan_list (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut G) (black : V → Bool)
    (P : CBStartRowsAt (by omega : 1 < D) c black (by omega : 2 ≤ p)) :
    cbStartList P = startList c black hD hp := by
  unfold cbStartList startList
  congr 1
  funext i
  exact (P (c.selectedSiteOrder i)).endpoint

theorem start_mean (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut G) (black : V → Bool)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true)
    (B : Finset V) (hB : c.selectedEndpoints ⊆ B) :
    checkerboardCutMean D c H Finset.univ B p ≤ 4 * boundaryFactor (startList c black hD hp) := by
  let P := checkerboardStartingPlanAt (by omega : 1 < D) (by omega : 2 ≤ p) c black
  rw [← plan_list hD hp c black P]
  exact cbStart_mean P H hH B hB

theorem isolated_mean (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (B : Finset V) (hb : x ∈ B) :
    let v : c.AugmentedSite c.selectedEndpoints :=
      ⟨⟨x, c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx)⟩, hx⟩
    let E := startAt c black hD hp v
    checkerboardCutMean D c H Finset.univ B p ≤ E.factor * (1 - 1 / (E.Dim : ℝ)) *
      checkerboardCutMean D (c.fullDeletion x) H Finset.univ B p := by
  intro v E
  let P := checkerboardStartingPlanAt (by omega : 1 < D) (by omega : 2 ≤ p)
    (checkerboardRootOnly c x) black
  obtain ⟨e, he, hprice⟩ := root_only_price c black hD hp x hx
  refine checkerboard_detached_average (by omega : 2 ≤ p) c x hx hf H B _ fun h ↦ ?_
  exact checkerboard_detached_fixed_of_plan true c black x hx hf H hH h B hb P _
    ⟨e, (plan_list hD hp _ black P).trans he, hprice.le⟩

end PEPSProofs.ReadoutBorn.CheckerboardScale

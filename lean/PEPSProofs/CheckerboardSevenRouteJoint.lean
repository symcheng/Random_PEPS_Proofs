import PEPSProofs.CheckerboardSevenRouteInduction
import PEPSProofs.CheckerboardSevenTracedJoint
import PEPSProofs.CheckerboardSevenBondTable

/-! Reattach the seed to the actual route. The spin and polygon checks are separate inputs. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open CheckerboardSeven SevenGiftCertificate.TracedDimer
open scoped Classical ENNReal

theorem routed_cuts : RoutedCuts seedLog := by
  intro l _ _ _ he phase r _ P y v hp _ _ B S _ x _ ho a _ hxa A Z hR
  have hH : ∀ w ∈ P, checkerboardSevenBlack he phase w = true := fun _ hw ↦ hp hw
  obtain ⟨u,w,hcut,hw⟩ := shared_by_route hH mixed_gifts hR y B
  exact ⟨u,w,hw,append_seed (route_subset hR) (seed_face_moments P y B ho hxa) hcut⟩

theorem joint_after_routes (hs : SpinChecks) (hp : PolygonCounts) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  exact joint_after_windows hs hp routed_cuts

end PEPSProofs.ReadoutBorn.SevenBoundary

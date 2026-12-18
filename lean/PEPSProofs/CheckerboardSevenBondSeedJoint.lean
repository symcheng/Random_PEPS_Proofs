import PEPSProofs.CheckerboardSevenBondRemaining
import PEPSProofs.CheckerboardSevenBondCertificate

/-! Reduce D=7 to uncovered segments and the three finite certificate families. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

/-- Restricted to the actual ball, history, exterior components and selected faces.
Only uncovered segments with at least three vertices and a sensitive receipt remain. -/
def RoutedRemainder : Prop :=
  ∀ (l : ℕ) [NeZero l] [Fact (1 < l)] [Fact (2 < l)]
    (he : 2 ∣ l) (phase : ZMod 2) (r : ℕ), checkerboardUseBall l r →
    ∀ (P : Finset (TorusVertex l l)) (y : P → Fin 2) (v : TorusVertex l l),
    (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true} →
    checkerboardSevenBlack he phase v = true → v ∉ P →
    let B := torusPrefixBall v r
    ∀ S ∈ exteriorRootComponents (torusGraph l l) B v,
    ∀ x ∈ S, x ∉ B → ∀ a ∈ checkerboardSevenSelectedFaces S,
    x ∈ checkerboardSevenFaceSites a →
    Remaining (checkerboardSevenBlack he phase) (checkerboardSevenFaceSites a)
      (checkerboardSevenFaceHalo S) P y B

theorem routedCuts_of_remainder (hc : RoutedRemainder) : RoutedCuts seedLog := by
  intro l _ _ _ he phase r hr P y v hp hb hv B S hs x hx ho a ha hxa A Z hR
  have hg : Remaining (checkerboardSevenBlack he phase) (checkerboardSevenFaceSites a)
      (checkerboardSevenFaceHalo S) P y B :=
    hc l he phase r hr P y v hp hb hv S hs x hx ho a ha hxa
  have hH : ∀ w ∈ P, checkerboardSevenBlack he phase w = true := fun _ h ↦ hp h
  obtain ⟨u, w, hw, h⟩ := shared_remainder hH hg hR
  exact ⟨u, w, hw, append_seed (route_subset hR) (seed_face_moments P y B ho hxa) h⟩

theorem joint_of_remainder (hs : SpinChecks) (hp : PolygonCounts) (hw : SevenWindowChecks)
    (hc : RoutedRemainder) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  exact joint_of_certificate hs hp hw (routedCuts_of_remainder hc)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
